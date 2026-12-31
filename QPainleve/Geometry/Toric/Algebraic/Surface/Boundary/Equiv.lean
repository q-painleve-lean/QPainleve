/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Center
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.StrictTransform
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.DenseTorus
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Map
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres

import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Toric boundaries under fan equivalence

A fan equivalence identifies the reduced toric boundaries and carries each ray's
prime divisor to the prime divisor of the corresponding ray. These are equalities
of pulled-back ideal sheaves on the toric schemes, so they can be used to transport
boundary embeddings and centers on those boundaries.

The comparison uses `FanHom.affineChartι_comp_finiteFanSchemeHom`
for chart naturality and `Fan.Ray.ker_binomialCenterEval` for the center equation.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace AddMonoidAlgebra
open TauCeti.AlgebraicGeometry (LineBundleClass)
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.FanEquiv

section Boundary

variable (R : Type u) [CommRing R]
variable {N N' : Type u} {V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'} (e : FanEquiv Φ Ψ)

section Reduced

variable [_root_.IsReduced R]

/-- The reduced boundary ideal pulls back to the reduced boundary ideal. -/
theorem comap_boundaryIdealSheaf_finiteFanSchemeHom
    (h₀ : Nonempty Φ.cones) (h₁ : Nonempty Ψ.cones) :
    (Ψ.boundaryIdealSheaf R).comap (e.toFanHom.finiteFanSchemeHom R) =
      Φ.boundaryIdealSheaf R := by
  rw [Fan.boundaryIdealSheaf_eq_vanishingIdeal, Fan.boundaryIdealSheaf_eq_vanishingIdeal,
    comap_vanishingIdeal_of_isOpenImmersion]
  congr 1
  apply SetLike.coe_injective
  simp only [Closeds.coe_mk, Set.preimage_compl, e.preimage_range_zeroChart R
    (Φ.bot_mem h₀.some.property) (Ψ.bot_mem h₁.some.property)]

/-- The restriction of a toric isomorphism to the reduced closed boundary. -/
noncomputable def boundaryIso (h₀ : Nonempty Φ.cones) (h₁ : Nonempty Ψ.cones) :
    (Φ.boundaryIdealSheaf R).subscheme ≅ (Ψ.boundaryIdealSheaf R).subscheme := by
  let I := Φ.boundaryIdealSheaf R
  let J := Ψ.boundaryIdealSheaf R
  have hJ : J.comap (e.toFanHom.finiteFanSchemeHom R) = I :=
    e.comap_boundaryIdealSheaf_finiteFanSchemeHom R h₀ h₁
  let f := subschemeMap I J (e.toFanHom.finiteFanSchemeHom R) (le_map_iff_comap_le.mpr hJ.le)
  have hpb : IsPullback I.subschemeι f (e.toFanHom.finiteFanSchemeHom R) J.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (subschemeMap_subschemeι _ _ _ _).symm
      (by simpa only [ker_subschemeι] using hJ)
  letI := hpb.isIso_snd_of_isIso
  exact asIso f

/-- The boundary restriction intertwines the two boundary inclusions. -/
@[reassoc (attr := simp)]
theorem boundaryIso_hom_subschemeι (h₀ : Nonempty Φ.cones) (h₁ : Nonempty Ψ.cones) :
    (e.boundaryIso R h₀ h₁).hom ≫ (Ψ.boundaryIdealSheaf R).subschemeι =
      (Φ.boundaryIdealSheaf R).subschemeι ≫ e.toFanHom.finiteFanSchemeHom R :=
  subschemeMap_subschemeι _ _ _
    (le_map_iff_comap_le.mpr (e.comap_boundaryIdealSheaf_finiteFanSchemeHom R h₀ h₁).le)

end Reduced

variable [IsDomain R] [IsNoetherianRing R]

-- In the chart of one ray, the boundary generic point belongs to that ray.
private theorem rayGenericPoint_specializes_of_mem_rayChart (ρ : Ψ.Ray) {x : Ψ.finiteFanScheme R}
    (hx : x ∈ Set.range (Ψ.affineChartι R ρ.toCone))
    (ht : x ∉ Set.range (Ψ.affineChartι R ⟨⊥, Ψ.bot_mem ρ.toCone.property⟩)) :
    (Ψ.rayGenericPoint R ρ).val ⤳ x := by
  have h := ht
  rw [← Set.mem_compl_iff, ← Ψ.coe_support_boundaryIdealSheaf R (h₀ := ⟨ρ.toCone⟩),
    Ψ.coe_support_boundaryIdealSheaf_eq_iUnion_closure R] at h
  obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp h
  have hspec : (Ψ.rayGenericPoint R τ).val ⤳ x := specializes_iff_mem_closure.mpr hτ
  have hm := (Ψ.affineChartι R ρ.toCone).isOpenEmbedding.isOpen_range
    |>.stableUnderGeneralization hspec hx
  have hle := (Fan.rayGenericPoint_mem_range_affineChartι_iff _ τ ρ.toCone).mp hm
  let a := (τ).toToricRay Ψ ρ.toCone hle
  let b := ρ.toToricRay Ψ ρ.toCone le_rfl
  have hab : a = b := by
    apply ToricRay.eq_of_toPointedCone_le (Ψ.isToricCone ρ.toCone.property).salient
    rw [Fan.Ray.toPointedCone_toToricRay, Fan.Ray.toPointedCone_toToricRay]
    exact hle
  have heq : τ = ρ := by
    apply Subtype.ext
    apply Subtype.ext
    simpa only [a, b, Fan.Ray.toPointedCone_toToricRay] using congrArg ToricRay.toPointedCone hab
  exact heq ▸ hspec

private theorem rayGenericPoint_specializes_finiteFanSchemeHom (ρ : Φ.Ray) :
    (Ψ.rayGenericPoint R (e.rayEquiv ρ)).val ⤳
      e.toFanHom.finiteFanSchemeHom R (Φ.rayGenericPoint R ρ).val := by
  apply rayGenericPoint_specializes_of_mem_rayChart R (e.rayEquiv ρ)
  · rw [toCone_rayEquiv]
    exact e.mapsTo_affineChartι R ρ.toCone
      ((Fan.rayGenericPoint_mem_range_affineChartι_iff _ ρ ρ.toCone).mpr le_rfl)
  · have h := Fan.rayGenericPoint_notMem_range_affineChartι_bot R ρ
      (Φ.bot_mem ρ.toCone.property)
    intro hm
    apply h
    rw [← e.preimage_range_zeroChart R (Φ.bot_mem ρ.toCone.property)
      (Ψ.bot_mem (e.rayEquiv ρ).toCone.property)]
    exact hm

/-- The toric morphism carries each ray divisor's generic point to the generic point
of its image ray divisor. -/
theorem finiteFanSchemeHom_rayGenericPoint (ρ : Φ.Ray) :
    e.toFanHom.finiteFanSchemeHom R (Φ.rayGenericPoint R ρ).val =
      (Ψ.rayGenericPoint R (e.rayEquiv ρ)).val := by
  have h := e.rayGenericPoint_specializes_finiteFanSchemeHom R ρ
  have hinv := e.symm.rayGenericPoint_specializes_finiteFanSchemeHom R (e.rayEquiv ρ)
  rw [← rayEquiv_symm, Equiv.symm_apply_apply] at hinv
  have hcomp : e.symm.toFanHom.finiteFanSchemeHom R ≫ e.toFanHom.finiteFanSchemeHom R =
      𝟙 (Ψ.finiteFanScheme R) := by
    simpa only [symm_symm] using e.symm.finiteFanSchemeHom_comp_symm R
  have hinv' := hinv.map (e.toFanHom.finiteFanSchemeHom R).continuous
  have hinv'' : e.toFanHom.finiteFanSchemeHom R (Φ.rayGenericPoint R ρ).val ⤳
      (Ψ.rayGenericPoint R (e.rayEquiv ρ)).val := by
    simpa only [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.id_base, TopCat.coe_id, id_eq]
      using hinv'
  exact (hinv''.antisymm h).eq

/-- A fan equivalence pulls the ideal of the image ray divisor back to the ideal
of the original ray divisor. -/
theorem comap_rayIdealSheaf_finiteFanSchemeHom (ρ : Φ.Ray) :
    (Ψ.rayIdealSheaf R (e.rayEquiv ρ)).comap (e.toFanHom.finiteFanSchemeHom R) =
      Φ.rayIdealSheaf R ρ := by
  simpa only [e.finiteFanSchemeHom_rayGenericPoint R ρ,
    Fan.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint] using
    comap_vanishingIdeal_closure_singleton_apply (e.toFanHom.finiteFanSchemeHom R)
      (Φ.rayGenericPoint R ρ).val

variable [UniqueFactorizationMonoid R]

/-- Pullback along a fan equivalence carries the class of the image ray divisor to the
class of the original ray divisor. -/
theorem pullback_primeDivisorClass_rayGenericPoint (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
    (ρ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI : Nonempty Ψ.cones := ⟨(e.rayEquiv ρ).toCone⟩
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    letI := hΨ.uniqueFactorizationMonoid_stalk R
    LineBundleClass.pullback (e.toFanHom.finiteFanSchemeHom R)
      (LineBundleClass.primeDivisorClass (Ψ.rayGenericPoint R (e.rayEquiv ρ))) =
      LineBundleClass.primeDivisorClass (Φ.rayGenericPoint R ρ) := by
  let : Nonempty Φ.cones := ⟨ρ.toCone⟩
  let : Nonempty Ψ.cones := ⟨(e.rayEquiv ρ).toCone⟩
  let := hΦ.uniqueFactorizationMonoid_stalk R
  let := hΨ.uniqueFactorizationMonoid_stalk R
  have h := LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
    (e.toFanHom.finiteFanSchemeHom R) (Φ.rayGenericPoint R ρ)
  have he :
      AlgebraicGeometry.CodimensionOnePoint.mapOfIsOpenImmersion (e.toFanHom.finiteFanSchemeHom R)
        (Φ.rayGenericPoint R ρ) =
          Ψ.rayGenericPoint R (e.rayEquiv ρ) := by
    apply Subtype.ext
    rw [AlgebraicGeometry.CodimensionOnePoint.coe_mapOfIsOpenImmersion,
      e.finiteFanSchemeHom_rayGenericPoint R ρ]
  simpa only [he] using h

end Boundary

section Over

variable (R : Type u) [CommRing R] [_root_.IsReduced R]
variable {N N' : Type u} {V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'} (e : FanEquiv Φ Ψ)

/-- The induced boundary isomorphism respects the structure morphisms. -/
instance isOver_boundaryIso_hom (hΦ₀ : Nonempty Φ.cones) (hΨ₀ : Nonempty Ψ.cones) :
    (e.boundaryIso R hΦ₀ hΨ₀).hom.IsOver (Spec (.of R)) := ⟨by
  rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc,
    boundaryIso_hom_subschemeι R e, Category.assoc, Ψ.finiteFanScheme_over R,
    e.toFanHom.finiteFanSchemeHom_comp_finiteFanSchemeToSpec R,
    ← Φ.finiteFanScheme_over R, ← Scheme.IdealSheafData.over_eq_subschemeι_comp]⟩

end Over

section Centers

variable (k : Type u) [Field k]
variable {N N' : Type u} {V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'} (e : FanEquiv Φ Ψ)
  (ρ : Φ.Ray)

private theorem mapsTo_rayCone :
    Set.MapsTo e.toFanHom.realMap
      (ρ.toCone.val : Set V) ((e.rayEquiv ρ).toCone.val : Set V') := by
  simpa only [toCone_rayEquiv] using e.mapsTo_coneEquiv ρ.toCone

local notation "F" => mapDomainAlgHom k k (dualSemigroupMap Φ.lattice Ψ.lattice
  e.toFanHom.latticeMap e.toFanHom.realMap e.toFanHom.map_lattice (mapsTo_rayCone e ρ))
local notation "I" =>
  rayChartIdeal Φ.lattice (Φ.isToricCone ρ.toCone.property) k (ρ.toToricRay Φ ρ.toCone le_rfl)
local notation "J" =>
  rayChartIdeal Ψ.lattice (Ψ.isToricCone (Subtype.property (Fan.Ray.toCone Ψ (e.rayEquiv ρ))))
    k (Fan.Ray.toToricRay Ψ (e.rayEquiv ρ) (Fan.Ray.toCone Ψ (e.rayEquiv ρ)) le_rfl)

-- Read the equality of ray generic points in the affine chart as an equality of prime ideals.
private theorem comap_rayChartIdeal :
    Ideal.comap F I = J := by
  let a := rayChartPoint Φ.lattice (Φ.isToricCone ρ.toCone.property) k
    (Fan.Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl)
  let b := rayChartPoint Ψ.lattice (Ψ.isToricCone (e.rayEquiv ρ).toCone.property) k
    (Fan.Ray.toPointedCone_toToricRay Ψ (e.rayEquiv ρ) (e.rayEquiv ρ).toCone le_rfl)
  let q := affineChartMap k Φ.lattice Ψ.lattice e.toFanHom.latticeMap
    e.toFanHom.realMap e.toFanHom.map_lattice (mapsTo_rayCone e ρ)
  have h : q a.val = b.val := by
    apply (Ψ.affineChartι k (e.rayEquiv ρ).toCone).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,
      ← e.toFanHom.affineChartι_comp_finiteFanSchemeHom k _ _ (mapsTo_rayCone e ρ),
      Scheme.Hom.comp_apply]
    simpa only [Fan.coe_rayGenericPoint_eq_rayChartPoint] using
      e.finiteFanSchemeHom_rayGenericPoint k ρ
  have ha := congrArg
    (fun x : affineChart k Ψ.lattice (e.rayEquiv ρ).toCone.val ↦
      (show PrimeSpectrum
        (affineChartRing k Ψ.lattice (e.rayEquiv ρ).toCone.val) from x).asIdeal) h
  simp only [q, affineChartMap_def, Spec.map_apply, CommRingCat.hom_ofHom] at ha
  -- Identify the points of the affine charts with their versions in the prime spectra.
  change (PrimeSpectrum.comap (F).toRingHom a.val).asIdeal =
    (b.val : PrimeSpectrum _).asIdeal at ha
  have haI : (a.val : PrimeSpectrum _).asIdeal = I := rayChartPoint_asIdeal _ _ _ _
  have hbJ : (b.val : PrimeSpectrum _).asIdeal = J := rayChartPoint_asIdeal _ _ _ _
  calc
    _ = Ideal.comap (F).toRingHom (a.val : PrimeSpectrum _).asIdeal :=
      congrArg (Ideal.comap (F).toRingHom) haI.symm
    _ = (PrimeSpectrum.comap (F).toRingHom (a.val : PrimeSpectrum _)).asIdeal :=
      (PrimeSpectrum.comap_asIdeal (F).toRingHom _).symm
    _ = _ := ha.trans hbJ

variable {m : N →+ ℤ} {m' : N' →+ ℤ}
  (hdim : Module.finrank ℤ N = 2) (hdim' : Module.finrank ℤ N' = 2)
  (hm : m ρ.primitiveGenerator = 0) (hm' : m' (e.rayEquiv ρ).primitiveGenerator = 0)
  (hprim : Function.Surjective m) (hprim' : Function.Surjective m') (c : kˣ)

private theorem binomialCenterEval_comp
    (hchar : m'.comp (e.latticeEquiv : N →+ N') = m) :
    (ρ.binomialCenterEval k hdim hm hprim c).comp F =
      (e.rayEquiv ρ).binomialCenterEval k hdim' hm' hprim' c := by
  let a := (ρ.binomialCenterEval k hdim hm hprim c).comp F
  let b := (e.rayEquiv ρ).binomialCenterEval k hdim' hm' hprim' c
  have hχ : dualSemigroupMap Φ.lattice Ψ.lattice e.toFanHom.latticeMap
      e.toFanHom.realMap e.toFanHom.map_lattice (mapsTo_rayCone e ρ)
        ((e.rayEquiv ρ).chartCharacter hm') =
      ρ.chartCharacter hm := by
    apply Subtype.ext
    simpa only [coe_dualSemigroupMap, Fan.Ray.coe_chartCharacter, toFanHom_latticeMap] using hchar
  have hker : RingHom.ker (RingHomClass.toRingHom b) ≤
      RingHom.ker (RingHomClass.toRingHom a) := by
    rw [show RingHom.ker (RingHomClass.toRingHom b) = _ from
      (e.rayEquiv ρ).ker_binomialCenterEval k hdim' hm' hprim' c]
    refine sup_le (fun x hx ↦ ?_) ?_
    · have hmem : F x ∈ I := by
        rw [← comap_rayChartIdeal (k := k) e ρ] at hx
        exact hx
      let b₀ : affineChartRing k Φ.lattice ρ.toCone.val :=
        1 + algebraMap k _ (c : k) * single (ρ.chartCharacter hm) 1
      have hle := le_sup_left (a := I) (b := Ideal.span {b₀})
      rw [← ρ.ker_binomialCenterEval k hdim hm hprim c] at hle
      exact RingHom.mem_ker.mpr (RingHom.mem_ker.mp (hle hmem))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply RingHom.mem_ker.mpr
      simp only [a, RingHom.coe_coe, map_add, map_one, map_mul, AlgHom.comp_apply, AlgHom.commutes,
        mapDomainAlgHom_apply, mapDomain_single, hχ,
        Fan.Ray.binomialCenterEval_character, Algebra.algebraMap_self_apply]
      simp
  -- Both kernels are maximal, and a homomorphism to the base field is determined by its kernel.
  have hmax : (RingHom.ker (RingHomClass.toRingHom b)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨algebraMap k _ a, b.commutes a⟩
  exact (AlgHom.ker_injective_of_surjective Function.surjective_id
    (hmax.eq_of_le (RingHom.ker_ne_top _) hker)).symm

/-- Matching primitive orbit characters give the same binomial parameter under a fan
equivalence. This is an equality of sections in the ambient toric scheme. -/
theorem binomialCenter_comp_finiteFanSchemeHom
    (hchar : m'.comp (e.latticeEquiv : N →+ N') = m) :
    ρ.binomialCenter k hdim hm hprim c ≫ e.toFanHom.finiteFanSchemeHom k =
      (e.rayEquiv ρ).binomialCenter k hdim' hm' hprim' c := by
  have h := binomialCenterEval_comp (k := k) e ρ hdim hdim' hm hm' hprim hprim' c hchar
  have hf : (ρ.binomialCenterEval k hdim hm hprim c).toRingHom.comp (F).toRingHom =
      ((e.rayEquiv ρ).binomialCenterEval k hdim' hm' hprim' c).toRingHom :=
    congrArg AlgHom.toRingHom h
  rw [Fan.Ray.binomialCenter_def, Fan.Ray.binomialCenter_def, Category.assoc,
    e.toFanHom.affineChartι_comp_finiteFanSchemeHom k _ _ (mapsTo_rayCone e ρ),
    affineChartMap_def, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]

/-- Under compatible orbit characters, the image binomial center pulls back to the
original center as a closed subscheme. -/
theorem comap_ker_binomialCenter_finiteFanSchemeHom
    (hchar : m'.comp (e.latticeEquiv : N →+ N') = m) :
    ((e.rayEquiv ρ).binomialCenter k hdim' hm' hprim' c).ker.comap
        (e.toFanHom.finiteFanSchemeHom k) =
      (ρ.binomialCenter k hdim hm hprim c).ker := by
  rw [← e.binomialCenter_comp_finiteFanSchemeHom k ρ hdim hdim' hm hm' hprim hprim' c hchar,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

/-- The boundary restriction of a fan equivalence transports the binomial points
for matching orbit characters. -/
theorem binomialCenterOnBoundary_comp_boundaryIso
    (hchar : m'.comp (e.latticeEquiv : N →+ N') = m) :
    ρ.binomialCenterOnBoundary k hdim hm hprim c ≫
        (e.boundaryIso k ⟨ρ.toCone⟩ ⟨(e.rayEquiv ρ).toCone⟩).hom =
      (e.rayEquiv ρ).binomialCenterOnBoundary k hdim' hm' hprim' c := by
  apply (cancel_mono (Ψ.boundaryIdealSheaf k).subschemeι).mp
  rw [Category.assoc, e.boundaryIso_hom_subschemeι k, ← Category.assoc,
    Fan.Ray.binomialCenterOnBoundary_comp_subschemeι (k := k),
    Fan.Ray.binomialCenterOnBoundary_comp_subschemeι (k := k)]
  exact e.binomialCenter_comp_finiteFanSchemeHom k ρ hdim hdim' hm hm' hprim hprim' c hchar

/-- The ideal of an internal center on the image boundary pulls back to the original
center ideal under the compatibility of orbit characters. -/
theorem comap_ker_binomialCenterOnBoundary_boundaryIso
    (hchar : m'.comp (e.latticeEquiv : N →+ N') = m) :
    ((e.rayEquiv ρ).binomialCenterOnBoundary k hdim' hm' hprim' c).ker.comap
        (e.boundaryIso k ⟨ρ.toCone⟩ ⟨(e.rayEquiv ρ).toCone⟩).hom =
      (ρ.binomialCenterOnBoundary k hdim hm hprim c).ker := by
  rw [← e.binomialCenterOnBoundary_comp_boundaryIso k ρ hdim hdim' hm hm' hprim hprim' c hchar,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

end Centers

end TauCeti.Toric.FanEquiv
