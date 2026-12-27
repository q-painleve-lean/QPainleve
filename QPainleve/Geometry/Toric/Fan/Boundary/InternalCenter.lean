/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Component
public import QPainleve.LinearAlgebra.Determinant.Dual

import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Internal centers on toric boundaries

An ordered basis of the rank-two lattice determines a primitive determinant character
for each ray. The resulting binomial sections define effective Cartier ideals on the
relative boundary. Their supports are disjoint exactly when the rays differ or the
difference of their parameters is a unit.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- The determinant character of a primitive ray generator takes every integral value. -/
theorem Ray.surjective_detCharacter (ρ : Φ.Ray) (b : Module.Basis (Fin 2) ℤ N) :
    Function.Surjective (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom :=
  b.surjective_detDualEquiv_of_isPrimitive ρ.primitiveGenerator_isPrimitive

section

variable (k : Type u) [CommRing k] (b : Module.Basis (Fin 2) ℤ N)

local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))

/-- The same binomial section on a fixed ray can be written in the determinant character
of any other lattice basis. -/
theorem Ray.exists_binomialCenter_eq_of_basis (ρ : Φ.Ray) (d : Module.Basis (Fin 2) ℤ N)
    (c : kˣ) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    ∃ a : kˣ,
      ρ.binomialCenter k rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
          (ρ.surjective_detCharacter b) a =
        ρ.binomialCenter k rankTwo (d.detDualEquiv_self ρ.primitiveGenerator)
          (ρ.surjective_detCharacter d) c := by
  let : Nonempty Φ.cones := ⟨ρ.toCone⟩
  let p := ρ.binomialCenterOnBoundary k rankTwo (d.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter d) c
  let D := Φ.boundaryIdealSheaf k
  have hp : p ≫ D.subschemeι =
      ρ.binomialCenter k rankTwo (d.detDualEquiv_self ρ.primitiveGenerator)
        (ρ.surjective_detCharacter d) c :=
    ρ.binomialCenterOnBoundary_comp_subschemeι k rankTwo
      (d.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter d) c
  have hbase : p ≫ D.subschemeι ≫ Φ.finiteFanSchemeToSpec k = 𝟙 _ := by
    rw [← Category.assoc, hp]
    exact ρ.binomialCenter_comp_structureMap k rankTwo
      (d.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter d) c
  have hchart : Set.range (p ≫ D.subschemeι) ⊆ Set.range (Φ.affineChartι k ρ.toCone) := by
    rw [hp, ρ.binomialCenter_def k rankTwo (d.detDualEquiv_self ρ.primitiveGenerator)
      (ρ.surjective_detCharacter d) c, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  obtain ⟨a, ha, _⟩ := ρ.exists_binomialCenterOnBoundary_eq_of_range_subset_rayChart k rankTwo
    (b.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter b) p hbase hchart
  refine ⟨a, ?_⟩
  have he := ρ.binomialCenterOnBoundary_comp_subschemeι k rankTwo
    (b.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter b) a
  exact he.symm.trans ((congrArg (· ≫ D.subschemeι) ha).trans hp)

local notation "boundary" => Φ.boundaryIdealSheaf k
local notation "χ(" ρ ")" => LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator ρ))

/-- The Cartier ideal on the relative boundary with orbit coordinate `z^v = -c⁻¹`,
where the character `z^v` has exponent `det(v, ·)` for the ray generator `v`. -/
def Ray.internalCenter (ρ : Φ.Ray) (c : kˣ) :
    {J : (boundary).subscheme.IdealSheafData // J.IsEffectiveCartier} :=
  ⟨(ρ.binomialCenterOnBoundary k rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c).ker,
    ρ.isEffectiveCartier_ker_binomialCenterOnBoundary k rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c⟩

@[simp]
theorem Ray.internalCenter_val (ρ : Φ.Ray) (c : kˣ) :
    (ρ.internalCenter k b c).val =
      (ρ.binomialCenterOnBoundary k rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c).ker := (rfl)

/-- Reversing the ordered basis and inverting the parameter gives the same Cartier
center on the relative boundary. -/
@[simp]
theorem Ray.internalCenter_reindex_swap (ρ : Φ.Ray) (c : kˣ) :
    ρ.internalCenter k (b.reindex (Equiv.swap 0 1)) c⁻¹ = ρ.internalCenter k b c := by
  apply Subtype.ext
  simp only [internalCenter_val]
  have hχ :
      ((b.reindex (Equiv.swap 0 1)).detDualEquiv ρ.primitiveGenerator).toAddMonoidHom =
        -χ(ρ) := by
    ext x
    simp
  -- Generalize the orbit character so its vanishing and surjectivity proofs transport with it.
  have h (m : N →+ ℤ) (hm : m = -χ(ρ))
      (hz : m ρ.primitiveGenerator = 0) (hs : Function.Surjective m) :
      ρ.binomialCenterOnBoundary k rankTwo hz hs c⁻¹ =
        ρ.binomialCenterOnBoundary k rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
          (ρ.surjective_detCharacter b) c := by
    subst m
    exact ρ.binomialCenterOnBoundary_neg_inv k rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
  exact congrArg Scheme.Hom.ker (h _ hχ _ _)

/-- In the original fan scheme, the center ideal is the kernel of the binomial section
in the primitive determinant character. -/
theorem Ray.map_internalCenter_subschemeι (ρ : Φ.Ray) (c : kˣ) :
    (ρ.internalCenter k b c).val.map (boundary).subschemeι =
      (ρ.binomialCenter k rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c).ker := by
  rw [Ray.internalCenter_val, Scheme.IdealSheafData.map_ker]
  exact congrArg Scheme.Hom.ker (ρ.binomialCenterOnBoundary_comp_subschemeι k rankTwo
    (m := χ(ρ)) (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c)

/-- A change of lattice basis can be absorbed into the parameter of the same
Cartier center on the toric boundary. -/
theorem Ray.exists_internalCenter_eq_of_basis (ρ : Φ.Ray)
    (d : Module.Basis (Fin 2) ℤ N) (c : kˣ) :
    ∃ a : kˣ, ρ.internalCenter k b a = ρ.internalCenter k d c := by
  obtain ⟨a, ha⟩ := ρ.exists_binomialCenter_eq_of_basis k b d c
  refine ⟨a, Subtype.ext ?_⟩
  let ι := (Φ.boundaryIdealSheaf k).subschemeι
  have hpoint (e : Module.Basis (Fin 2) ℤ N) (u : kˣ) :
      let h := e.detDualEquiv_self ρ.primitiveGenerator
      let hs := ρ.surjective_detCharacter e
      ρ.binomialCenterOnBoundary k rankTwo h hs u ≫ ι = ρ.binomialCenter k rankTwo h hs u :=
    ρ.binomialCenterOnBoundary_comp_subschemeι k _ _ _ _
  simp only [Ray.internalCenter_val]
  apply congrArg Scheme.Hom.ker
  apply (cancel_mono ι).mp
  rw [hpoint, hpoint]
  exact ha

/-- The internal center ideal on a fixed ray determines its parameter. -/
theorem Ray.internalCenter_injective (ρ : Φ.Ray) :
    Function.Injective (fun c : kˣ ↦ (ρ.internalCenter k b c).val) := by
  intro c d h
  have hker := congrArg (fun J ↦ Scheme.IdealSheafData.map J (boundary).subschemeι) h
  rw [ρ.map_internalCenter_subschemeι k, ρ.map_internalCenter_subschemeι k] at hker
  let hc := b.detDualEquiv_self ρ.primitiveGenerator
  let hp := ρ.surjective_detCharacter b
  exact ρ.binomialCenter_injective k rankTwo hc hp
    (((ρ.binomialCenter k rankTwo hc hp c).ker_eq_ker_iff_of_comp_eq_id
      (ρ.binomialCenter k rankTwo hc hp d) (ρ.binomialCenter_comp_structureMap k _ _ _ _)
      (ρ.binomialCenter_comp_structureMap k _ _ _ _)).mp hker)

/-- Two binomial sections meet exactly over the vanishing locus of their parameter difference
on the same ray. -/
theorem Ray.binomialCenter_apply_eq_iff (ρ τ : Φ.Ray) (c d : kˣ) (x : PrimeSpectrum k) :
    ρ.binomialCenter k rankTwo (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c x =
      τ.binomialCenter k rankTwo (b.detDualEquiv_self _) (τ.surjective_detCharacter b) d x ↔
      ρ = τ ∧ (c : k) - d ∈ x.asIdeal := by
  let K := x.asIdeal.ResidueField
  let u := Units.map (RingHom.toMonoidHom (algebraMap k K))
  let p (ν : Φ.Ray) (a : Kˣ) :=
    ν.binomialCenter K rankTwo (m := χ(ν)) (b.detDualEquiv_self _)
      (ν.surjective_detCharacter b) a
  have h := TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section
    (ρ.binomialCenter_comp_structureMap k rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c)
    (τ.binomialCenter_comp_structureMap k rankTwo (b.detDualEquiv_self _)
      (τ.surjective_detCharacter b) d)
    (Spec.algebraMap k K) (IsLocalRing.closedPoint K)
  rw [show (Spec.algebraMap k K) (IsLocalRing.closedPoint K) = x from
    Spec.map_algebraMap_residueField_closedPoint x] at h
  rw [← h, ← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero,
    ← (ρ.isPullback_binomialCenter k K rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c).w,
    ← (τ.isPullback_binomialCenter k K rankTwo (b.detDualEquiv_self _)
      (τ.surjective_detCharacter b) d).w]
  constructor
  · intro he
    have hh : p ρ (u c) = p τ (u d) :=
      (Φ.isPullback_finiteFanSchemeMap k K).hom_ext he
        ((ρ.binomialCenter_comp_structureMap K _ _ _ _).trans
          (τ.binomialCenter_comp_structureMap K _ _ _ _).symm)
    have hρ := ρ.eq_of_binomialCenter_eq K rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) (u c) (b.detDualEquiv_self _)
      (τ.surjective_detCharacter b) (u d) hh
    subst τ
    exact ⟨rfl, congrArg Units.val (ρ.binomialCenter_injective K _ _ _ hh)⟩
  rintro ⟨rfl, he⟩
  exact congrArg (fun z ↦ p ρ z ≫ Φ.finiteFanSchemeMap k K) (show u c = u d from Units.ext he)

/-- Sections on distinct rays are disjoint. On the same ray disjointness means
that the two parameters stay distinct at every prime of the base. -/
theorem disjoint_support_map_internalCenter_iff_isUnit {Y : Scheme.{u}}
    (j : (boundary).subscheme ⟶ Y) [IsClosedImmersion j] (ρ τ : Φ.Ray) (c d : kˣ) :
    Disjoint (((ρ.internalCenter k b c).val.map j).support : Set Y)
      (((τ.internalCenter k b d).val.map j).support : Set Y) ↔
        ρ ≠ τ ∨ IsUnit ((c : k) - d) := by
  let center (ρ : Φ.Ray) (c : kˣ) :=
    ρ.binomialCenterOnBoundary k rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
  have hsupport (ρ : Φ.Ray) (c : kˣ) :
      (((ρ.internalCenter k b c).val.map j).support : Set Y) = Set.range (center ρ c ≫ j) := by
    have : IsClosedImmersion (center ρ c) :=
      ρ.isClosedImmersion_binomialCenterOnBoundary k rankTwo (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c
    rw [Ray.internalCenter_val, Scheme.IdealSheafData.map_ker, Scheme.Hom.support_ker,
      (center ρ c ≫ j).isClosedEmbedding.isClosed_range.closure_eq]
  let p (ρ : Φ.Ray) (c : kˣ) :=
    ρ.binomialCenter k rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
  have he (ρ : Φ.Ray) (c : kˣ) : center ρ c ≫ (boundary).subschemeι = p ρ c :=
    ρ.binomialCenterOnBoundary_comp_subschemeι k _ _ _ _
  have hs (ρ : Φ.Ray) (c : kˣ) : p ρ c ≫ Φ.finiteFanSchemeToSpec k = 𝟙 _ :=
    ρ.binomialCenter_comp_structureMap k _ _ _ _
  rw [hsupport, hsupport, Set.disjoint_range_iff]
  have hpt (ρ : Φ.Ray) (c : kˣ) (x : Spec (.of k)) :
      (boundary).subschemeι (center ρ c x) = p ρ c x := by
    rw [← Scheme.Hom.comp_apply, he]
  have hmeet (x y : Spec (.of k)) :
      (center ρ c ≫ j) x = (center τ d ≫ j) y ↔ p ρ c x = p τ d y := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, j.isClosedEmbedding.injective.eq_iff,
      ← (boundary).subschemeι.isClosedEmbedding.injective.eq_iff, hpt, hpt]
  simp only [ne_eq, hmeet]
  rw [or_iff_not_imp_left, not_not]
  constructor
  · intro h hρ
    subst τ
    by_contra hn
    obtain ⟨I, hi, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    let x : Spec (.of k) := (⟨I, hi.isPrime⟩ : PrimeSpectrum k)
    apply h x x
    exact (ρ.binomialCenter_apply_eq_iff k b ρ c d x).mpr ⟨rfl, hmem⟩
  intro h x y heq
  have hxy : x = y := by
    have hg := congrArg (Φ.finiteFanSchemeToSpec k) heq
    rwa [section_apply (hs ρ c), section_apply (hs τ d)] at hg
  subst y
  obtain ⟨hr, hmem⟩ := (ρ.binomialCenter_apply_eq_iff k b τ c d x).mp heq
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (h hr))

end

section

variable (k : Type u) [Field k] (b : Module.Basis (Fin 2) ℤ N)

local notation "boundary" => Φ.boundaryIdealSheaf k
local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))

/-- A binomial center is the reduced ideal of a closed point in the smooth
locus of the toric boundary. -/
theorem Ray.exists_closedPoint_formallySmooth_internalCenter (ρ : Φ.Ray) (c : kˣ) :
    ∃ p : (boundary).subscheme, IsClosed ({p} : Set (boundary).subscheme) ∧
      (((boundary).subschemeι ≫ Φ.finiteFanSchemeToSpec k).stalkMap p).hom.FormallySmooth ∧
      (ρ.internalCenter k b c).val = ((boundary).subscheme.fromSpecResidueField p).ker := by
  let z := ρ.binomialCenterOnBoundary k rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter b) c
  let j := ρ.orbitToBoundary k rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter b)
  have : IsClosedImmersion z := ρ.isClosedImmersion_binomialCenterOnBoundary k rankTwo _ _ c
  have : IsOpenImmersion j := ρ.isOpenImmersion_orbitToBoundary k rankTwo _ _
  obtain ⟨p, hp, hi⟩ := ρ.exists_closedPoint_ker_binomialCenterOnBoundary k rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c
  refine ⟨p, hp, ?_, (ρ.internalCenter_val k b c).trans hi⟩
  have hzp : p ∈ Set.range z := by
    rw [← z.isClosedEmbedding.isClosed_range.closure_eq, ← z.support_ker, hi,
      Scheme.support_ker_fromSpecResidueField_of_isClosed hp]
    exact Set.mem_singleton _
  obtain ⟨q, rfl⟩ := ρ.range_binomialCenterOnBoundary_subset_range_orbitToBoundary k rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c hzp
  have : SmoothOfRelativeDimension 1 (j ≫ (boundary).subschemeι ≫
      Φ.finiteFanSchemeToSpec k) :=
    ρ.smoothOfRelativeDimension_orbitToBoundary k rankTwo _ _
  have : Smooth (j ≫ (boundary).subschemeι ≫ Φ.finiteFanSchemeToSpec k) :=
    SmoothOfRelativeDimension.smooth 1 _
  apply (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ (j.stalkMap q)).mp
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  apply Scheme.Hom.mem_smoothLocus.mp
  rw [Scheme.Hom.smoothLocus_eq_top]
  exact TopologicalSpace.Opens.mem_top q

/-- The reduced toric boundary has a regular stalk at each binomial center. -/
theorem Ray.isRegularLocalRing_stalk_of_mem_support_internalCenter (ρ : Φ.Ray) (c : kˣ)
    {p : (boundary).subscheme} (hp : p ∈ (ρ.internalCenter k b c).val.support) :
    IsRegularLocalRing ((boundary).subscheme.presheaf.stalk p) := by
  let z := ρ.binomialCenterOnBoundary k rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter b) c
  let j := ρ.orbitToBoundary k rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter b)
  have : IsClosedImmersion z := ρ.isClosedImmersion_binomialCenterOnBoundary k rankTwo _ _ c
  have : IsOpenImmersion j := ρ.isOpenImmersion_orbitToBoundary k rankTwo _ _
  have hz : p ∈ Set.range z := by
    rwa [Ray.internalCenter_val, ← SetLike.mem_coe, Scheme.Hom.support_ker,
      z.isClosedEmbedding.isClosed_range.closure_eq] at hp
  obtain ⟨q, rfl⟩ := ρ.range_binomialCenterOnBoundary_subset_range_orbitToBoundary k rankTwo
    (b.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter b) c hz
  have : SmoothOfRelativeDimension 1 (j ≫ (boundary).subschemeι ≫
      Φ.finiteFanSchemeToSpec k) :=
    ρ.smoothOfRelativeDimension_orbitToBoundary k rankTwo _ _
  have : Smooth (j ≫ (boundary).subschemeι ≫ Φ.finiteFanSchemeToSpec k) :=
    SmoothOfRelativeDimension.smooth 1 _
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion j q).mpr
    (isRegularLocalRing_stalk_of_smooth (j ≫ (boundary).subschemeι ≫
      Φ.finiteFanSchemeToSpec k) q)

/-- An internal center restricts to an effective Cartier ideal on every ray divisor. -/
theorem Ray.isEffectiveCartier_comap_internalCenter (ρ : Φ.Ray) (c : kˣ) (τ : Φ.Ray) :
    ((ρ.internalCenter k b c).val.comap (τ.rayDivisorToBoundary k)).IsEffectiveCartier := by
  rw [Ray.internalCenter_val]
  exact ρ.isEffectiveCartier_comap_ker_binomialCenterOnBoundary k rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c τ

/-- Over a field, two centers are disjoint exactly when their labels differ.
This also applies to the strict transform after any of the preceding internal blowups. -/
theorem disjoint_support_map_internalCenter_iff {Y : Scheme.{u}}
    (j : (boundary).subscheme ⟶ Y) [IsClosedImmersion j] (ρ τ : Φ.Ray) (c d : kˣ) :
    Disjoint (((ρ.internalCenter k b c).val.map j).support : Set Y)
      (((τ.internalCenter k b d).val.map j).support : Set Y) ↔ (ρ, c) ≠ (τ, d) := by
  rw [disjoint_support_map_internalCenter_iff_isUnit, isUnit_iff_ne_zero, sub_ne_zero]
  simp [Prod.ext_iff, Units.ext_iff, or_iff_not_imp_left]

end

end TauCeti.Toric.Fan
