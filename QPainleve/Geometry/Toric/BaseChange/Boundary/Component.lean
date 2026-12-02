/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.Stalk
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.BaseChange.FiniteType
import QPainleve.Geometry.Toric.BaseChange.Point.Basic
import QPainleve.Geometry.Toric.Fan.Ray
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Ray components of the toric boundary

Over a Noetherian domain the rays index the irreducible components of the reduced boundary.
Two components meet exactly when their rays lie in a common cone. At every base point the
distinguished section of a cone lies on precisely its ray components. Over a regular domain
these components are regular and have multiplicity one along the section.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Multiplicative
open Scheme.IdealSheafData TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

section Domain

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  (ρ : Φ.Ray) (hΦ : Φ.IsRegular)

/-- A ray divisor in a proper toric scheme is proper over the coefficient ring. -/
instance isProper_rayDivisor [IsProper (Φ.finiteFanSchemeToSpec R)] :
    IsProper ((Φ.rayDivisorIdeal R hΦ ρ).subscheme ↘ Spec (.of R)) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over R]
  infer_instance

section NonemptyFan

variable [Nonempty Φ.cones]

local notation "D" => Φ.toricBoundaryIdeal R inferInstance

/-- The reduced ray divisor is a closed subscheme of the reduced toric boundary. -/
theorem toricBoundaryIdeal_le_rayDivisorIdeal : D ≤ Φ.rayDivisorIdeal R hΦ ρ := by
  have : IsReduced (Φ.rayDivisorIdeal R hΦ ρ).subscheme := by
    rw [rayDivisorIdeal_def R]
    infer_instance
  rw [toricBoundaryIdeal_def R, ← ker_subschemeι (Φ.rayDivisorIdeal R hΦ ρ)]
  apply vanishingIdeal_le_ker_of_range_subset
  rw [range_subschemeι, coe_support_rayDivisorIdeal R]
  let hbot := Φ.bot_mem (inferInstance : Nonempty Φ.cones).some.property
  exact closure_minimal
    (Set.singleton_subset_iff.mpr (Φ.rayBoundaryChartPoint_notMem_zeroChart (R := R) hΦ ρ hbot))
    (Φ.affineChartι R ⟨⊥, hbot⟩).isOpenEmbedding.isOpen_range.isClosed_compl

/-- The closed immersion of a reduced ray component into the reduced toric boundary. -/
def Ray.rayDivisorToBoundary : (Φ.rayDivisorIdeal R hΦ ρ).subscheme ⟶ (D).subscheme :=
  inclusion (toricBoundaryIdeal_le_rayDivisorIdeal R ρ hΦ)

@[reassoc (attr := simp)]
theorem Ray.rayDivisorToBoundary_subschemeι :
    ρ.rayDivisorToBoundary R hΦ ≫ (D).subschemeι = (Φ.rayDivisorIdeal R hΦ ρ).subschemeι :=
  inclusion_subschemeι _

instance Ray.isOver_rayDivisorToBoundary :
    (ρ.rayDivisorToBoundary R hΦ).IsOver (Spec (.of R)) where
  comp_over := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, ρ.rayDivisorToBoundary_subschemeι R hΦ,
      ← over_eq_subschemeι_comp]

instance Ray.isClosedImmersion_rayDivisorToBoundary :
    IsClosedImmersion (ρ.rayDivisorToBoundary R hΦ) :=
  inferInstanceAs (IsClosedImmersion (inclusion (toricBoundaryIdeal_le_rayDivisorIdeal R ρ hΦ)))

/-- The closed ray components cover the reduced toric boundary. -/
theorem iUnion_range_rayDivisorToBoundary :
    ⋃ ρ : Φ.Ray, Set.range (ρ.rayDivisorToBoundary R hΦ) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : (D).subschemeι x ∈ ((D).support : Set (Φ.finiteFanScheme R)) := by
    rw [← range_subschemeι]
    exact Set.mem_range_self _
  rw [Φ.support_toricBoundaryIdeal_eq_iUnion_closure R hΦ, Set.mem_iUnion] at hx
  obtain ⟨ρ, hρ⟩ := hx
  rw [← Φ.coe_support_rayDivisorIdeal R hΦ, ← range_subschemeι] at hρ
  obtain ⟨y, hy⟩ := hρ
  apply Set.mem_iUnion.mpr
  refine ⟨ρ, y, (D).subschemeι.isClosedEmbedding.injective ?_⟩
  simpa only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] using hy

end NonemptyFan

/-- The image of any point of the base under the distinguished section of a cone lies on
a ray divisor exactly when the ray is a face of the cone. -/
theorem distinguishedPoint_mem_support_rayDivisor_iff
    (σ : Φ.cones) (ρ : Φ.Ray) (p : Spec (.of R)) :
    Φ.distinguishedSection (R := R) σ p ∈ (Φ.rayDivisorIdeal R hΦ ρ).support ↔ ρ.toCone ≤ σ := by
  classical
  let j := Φ.affineChartι R σ
  let d := facePointAlgebraHom Φ.lattice (⊤ : σ.val.Face) R
  let x : affineChart R Φ.lattice σ.val :=
    PrimeSpectrum.comap d.toRingHom p
  have hd : Φ.distinguishedSection (R := R) σ p = j x :=
    congrArg (fun f : Spec (CommRingCat.of R) ⟶ (Φ.finiteFanScheme R) ↦ f p)
      (Φ.distinguishedSection_def (R := R) σ)
  have hx : x ∈ ((Φ.rayDivisorIdeal R hΦ ρ).comap j).support ↔
      j x ∈ (Φ.rayDivisorIdeal R hΦ ρ).support := by
    rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage]
    rfl
  rw [hd, ← hx]
  by_cases h : ρ.toCone ≤ σ
  · rw [iff_true_intro h, Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ _ σ h]
    rw [← SetLike.mem_coe, coe_support_ofIdealTop, Spec_zeroLocus]
    let y : PrimeSpectrum (affineChartRing R Φ.lattice σ.val) := x
    -- Affine membership here is membership of the contracted prime in the zero locus.
    change (y ∈ PrimeSpectrum.zeroLocus _) ↔ True
    rw [iff_true, PrimeSpectrum.mem_zeroLocus, ← Ideal.coe_comap,
      Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (C := CommRingCat) _),
      SetLike.coe_subset_coe]
    let z : PrimeSpectrum R := p
    change _ ≤ Ideal.comap d.toRingHom z.asIdeal
    apply (rayChartIdeal_le_iff _ _ _ R _).mpr
    intro m hm
    change d _ ∈ z.asIdeal
    rw [facePointAlgebraHom_top_single_eq_zero_of_pos R _ _ _ _ _ hm]
    exact z.asIdeal.zero_mem
  · rw [iff_false_intro h, Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, support_top]
    exact Iff.rfl

/-- On a chart missing either ray, the scheme-theoretic intersection of the ray divisors is empty. -/
theorem comap_sup_rayDivisorIdeal_eq_top_of_not_contains (Φ : Fan i) (hΦ : Φ.IsRegular)
    {ρ τ : Φ.Ray} (σ : Φ.cones)
    (h : ¬ (ρ.toCone ≤ σ ∧ τ.toCone ≤ σ)) :
    (Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ).comap (Φ.affineChartι R σ) = ⊤ := by
  rcases not_and_or.mp h with hρ | hτ
  · simp [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ hρ]
  · simp [Φ.comap_rayDivisorIdeal_eq_top R hΦ τ σ hτ]

/-- If two ray divisors have no common cone, their scheme-theoretic intersection is empty. -/
theorem sup_rayDivisorIdeal_eq_top (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ τ : Φ.Ray}
    (h : ¬ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) :
    Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ = ⊤ := by
  apply ext_of_comap_openCover (Φ.affineChartOpenCover R)
  intro σ
  rw [comap_top]
  exact comap_sup_rayDivisorIdeal_eq_top_of_not_contains R Φ hΦ σ (fun hh ↦ h ⟨σ, hh⟩)

variable [Nonempty Φ.cones]

local notation "boundary" => Φ.toricBoundaryIdeal R inferInstance

/-- Distinct rays give incomparable closed subsets of the reduced boundary. -/
theorem range_rayDivisorToBoundary_subset_iff (ρ τ : Φ.Ray) :
    Set.range (ρ.rayDivisorToBoundary R hΦ) ⊆ Set.range (τ.rayDivisorToBoundary R hΦ) ↔
      ρ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Set.Subset.rfl⟩
  let η := genericPoint (Spec (.of R))
  have hp : Φ.distinguishedSection (R := R) ρ.toCone η ∈
      ((Φ.rayDivisorIdeal R hΦ ρ).support : Set _) :=
    (Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ ρ.toCone ρ η).2 le_rfl
  obtain ⟨x, hx⟩ := (range_subschemeι (Φ.rayDivisorIdeal R hΦ ρ)).symm ▸ hp
  obtain ⟨y, hy⟩ := h (Set.mem_range_self x)
  have hy' := congrArg (boundary).subschemeι hy
  simp only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] at hy'
  have hτ : Φ.distinguishedSection (R := R) ρ.toCone η ∈
      ((Φ.rayDivisorIdeal R hΦ τ).support : Set _) :=
    range_subschemeι (Φ.rayDivisorIdeal R hΦ τ) ▸ Set.mem_range.mpr ⟨y, hy'.trans hx⟩
  apply Ray.primitiveGenerator_injective
  exact (τ.primitiveGenerator_eq_of_toCone_le_hull ρ.toCone_eq_hull_primitiveGenerator
    ρ.primitiveGenerator_isPrimitive
    ((Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ ρ.toCone τ η).1 hτ)).symm

/-- The irreducible components of the reduced boundary are exactly the images of the
ray divisors. -/
theorem irreducibleComponents_toricBoundary :
    irreducibleComponents (boundary).subscheme =
      Set.range (fun ρ : Φ.Ray ↦ Set.range (ρ.rayDivisorToBoundary R hΦ)) := by
  let C (ρ : Φ.Ray) := Set.range (ρ.rayDivisorToBoundary R hΦ)
  have hc (ρ : Φ.Ray) : IsClosed (C ρ) :=
    (ρ.rayDivisorToBoundary R hΦ).isClosedEmbedding.isClosed_range
  have hi (ρ : Φ.Ray) : IsIrreducible (C ρ) := by
    simpa only [C, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ _).image (ρ.rayDivisorToBoundary R hΦ)
        (ρ.rayDivisorToBoundary R hΦ).continuous.continuousOn
  rw [TauCeti.irreducibleComponents_eq_setOf_maximal_mem (Set.finite_range C)
    (Set.forall_mem_range.mpr hc) (Set.forall_mem_range.mpr hi)
    ((Set.sUnion_range C).trans (iUnion_range_rayDivisorToBoundary R hΦ))]
  ext Z
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro ⟨ρ, rfl⟩
  refine ⟨Set.mem_range_self ρ, ?_⟩
  rintro _ ⟨τ, rfl⟩ h
  exact (range_rayDivisorToBoundary_subset_iff R hΦ ρ τ).mp h ▸ Set.Subset.rfl

/-- Rays index the irreducible components of the reduced toric boundary. -/
def rayEquivIrreducibleComponentsToricBoundary :
    Φ.Ray ≃ irreducibleComponents (boundary).subscheme :=
  Equiv.ofBijective
    (fun ρ ↦ ⟨Set.range (ρ.rayDivisorToBoundary R hΦ), by
      rw [irreducibleComponents_toricBoundary R hΦ]
      exact Set.mem_range_self ρ⟩)
    ⟨fun ρ τ h ↦ (range_rayDivisorToBoundary_subset_iff R hΦ ρ τ).mp (congrArg Subtype.val h).le,
      fun C ↦ by
        obtain ⟨ρ, hρ⟩ :=
          (Set.ext_iff.mp (irreducibleComponents_toricBoundary R hΦ) C.val).mp C.property
        exact ⟨ρ, Subtype.ext hρ⟩⟩

@[simp]
theorem coe_rayEquivIrreducibleComponentsToricBoundary (ρ : Φ.Ray) :
    (rayEquivIrreducibleComponentsToricBoundary R hΦ ρ : Set (boundary).subscheme) =
      Set.range (ρ.rayDivisorToBoundary R hΦ) := by
  rfl

/-- The images of two boundary ray divisors meet exactly when both rays lie in a common cone. -/
theorem range_rayDivisorToBoundary_inter_nonempty_iff (ρ τ : Φ.Ray) :
    (Set.range (ρ.rayDivisorToBoundary R hΦ) ∩
      Set.range (τ.rayDivisorToBoundary R hΦ)).Nonempty ↔
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ := by
  constructor
  · rintro ⟨x, hx, hy⟩
    by_contra hn
    have himage (r : Φ.Ray) (hr : x ∈ Set.range (r.rayDivisorToBoundary R hΦ)) :
        (boundary).subschemeι x ∈ ((Φ.rayDivisorIdeal R hΦ r).support : Set _) := by
      obtain ⟨y, rfl⟩ := hr
      rw [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι, ← range_subschemeι]
      exact Set.mem_range_self y
    have hempty := Φ.sup_rayDivisorIdeal_eq_top R hΦ hn
    have hx' : (boundary).subschemeι x ∈
        ((Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ).support : Set _) := by
      rw [support_sup, Closeds.coe_inf]
      exact ⟨himage ρ hx, himage τ hy⟩
    rw [hempty, support_top] at hx'
    exact hx'
  · rintro ⟨σ, hρ, hτ⟩
    let η := genericPoint (Spec (.of R))
    let p := Φ.distinguishedSection (R := R) σ η
    have hp : p ∈ ((Φ.rayDivisorIdeal R hΦ ρ).support : Set (Φ.finiteFanScheme R)) :=
      (Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ ρ η).mpr hρ
    have hq : p ∈ ((Φ.rayDivisorIdeal R hΦ τ).support : Set (Φ.finiteFanScheme R)) :=
      (Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ τ η).mpr hτ
    obtain ⟨x, hx⟩ := (range_subschemeι (Φ.rayDivisorIdeal R hΦ ρ)).symm ▸ hp
    obtain ⟨y, hy⟩ := (range_subschemeι (Φ.rayDivisorIdeal R hΦ τ)).symm ▸ hq
    refine ⟨ρ.rayDivisorToBoundary R hΦ x, Set.mem_range_self _, y, ?_⟩
    apply (boundary).subschemeι.isClosedEmbedding.injective
    simpa only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] using hy.trans hx.symm

end Domain

variable (R : Type u) [CommRing R] [IsDomain R] [IsRegularRing R] (hΦ : Φ.IsRegular) (ρ : Φ.Ray)

local notation "D" => Φ.rayDivisorIdeal R hΦ ρ

private theorem isRegularLocalRing_stalk_rayDivisor (x : (D).subscheme) :
    IsRegularLocalRing ((D).subscheme.presheaf.stalk x) := by
  obtain ⟨σ, y, hy⟩ := Φ.exists_affineChartι_apply_eq R ((D).subschemeι x)
  let j := Φ.affineChartι R σ
  have hyD : y ∈ (((D).comap j).support : Set (affineChart R Φ.lattice σ.val)) := by
    rw [support_comap, Closeds.coe_preimage, Set.mem_preimage, hy, ← (D).range_subschemeι]
    exact Set.mem_range_self x
  have hρ : ρ.toCone ≤ σ := by
    by_contra h
    rw [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, support_top] at hyD
    exact hyD
  let hσ := Φ.isToricCone σ.property
  let I := rayChartIdeal Φ.lattice hσ (ρ.toToricRay Φ σ hρ) R
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective
    _ Ideal.Quotient.mk_surjective
  have hker : q.ker = (D).comap j := by
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ hρ, Scheme.Hom.ker_Spec_map]
    simp [I]
  let g := IsClosedImmersion.lift (D).subschemeι (q ≫ j) (by
    rw [ker_subschemeι, Scheme.Hom.ker_comp, hker]
    exact le_map_comap _ _)
  have hg : g ≫ (D).subschemeι = q ≫ j := IsClosedImmersion.lift_fac _ _ _
  have hpb := isPullback_of_isClosedImmersion q (D).subschemeι g j hg.symm
    (by rw [ker_subschemeι, hker])
  have : IsOpenImmersion g := MorphismProperty.of_isPullback hpb inferInstance
  have hyq : y ∈ Set.range q := by rwa [← hker, q.support_ker,
    q.isClosedEmbedding.isClosed_range.closure_eq] at hyD
  obtain ⟨z, hz⟩ := hyq
  have hx : g z = x := (D).subschemeι.isClosedEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply, hz, hy])
  have := ((isRegular_iff.mp hΦ) σ.val σ.property).isRegularRing_quotient_rayChartIdeal
    Φ.lattice hσ (ρ.toToricRay Φ σ hρ) R
  exact hx ▸ (isRegularLocalRing_stalk_iff_of_isOpenImmersion g z).mpr inferInstance

/-- Over a regular domain, every ray divisor of a regular fan is a regular scheme. -/
theorem isRegular_rayDivisor (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    TauCeti.AlgebraicGeometry.IsRegular (Φ.rayDivisorIdeal R hΦ ρ).subscheme := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Φ.rayDivisorIdeal R hΦ ρ).subschemeι
  exact ⟨isRegularLocalRing_stalk_rayDivisor R hΦ ρ⟩

open Classical in
/-- Over a regular domain, a ray divisor has multiplicity one at each point of the
distinguished section of a cone containing the ray, and multiplicity zero otherwise. -/
theorem stalkOrder_rayDivisor_distinguishedPoint
    (σ : Φ.cones) (ρ : Φ.Ray) (z : Spec (.of R)) :
    (Φ.rayDivisorIdeal R hΦ ρ).stalkOrder (Φ.distinguishedSection (R := R) σ z) =
      if ρ.toCone ≤ σ then 1 else 0 := by
  let p := Φ.distinguishedSection (R := R) σ z
  let J := Φ.rayDivisorIdeal R hΦ ρ
  have : SmoothOfRelativeDimension (Module.finrank ℤ N) (Φ.finiteFanSchemeToSpec R) :=
    Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec R hΦ
  have : Smooth (Φ.finiteFanSchemeToSpec R) :=
    SmoothOfRelativeDimension.smooth (Module.finrank ℤ N) _
  let : IsRegularLocalRing ((Φ.finiteFanScheme R).presheaf.stalk p) :=
    isRegularLocalRing_stalk_of_smooth (Φ.finiteFanSchemeToSpec R) p
  let : TauCeti.AlgebraicGeometry.IsRegular J.subscheme := Φ.isRegular_rayDivisor R hΦ ρ
  have hm := Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ ρ z
  split_ifs with h
  · have hp : p ∈ (J.support : Set (Φ.finiteFanScheme R)) := hm.mpr h
    rw [← J.range_subschemeι] at hp
    obtain ⟨x, hx⟩ := hp
    have : IsRegularLocalRing ((Φ.finiteFanScheme R).presheaf.stalk (J.subschemeι x)) :=
      hx.symm ▸ inferInstanceAs (IsRegularLocalRing ((Φ.finiteFanScheme R).presheaf.stalk p))
    have hD := Φ.isEffectiveCartier_rayDivisorIdeal R hΦ ρ
    have horder := (hD.stalkOrder_eq_one_iff_isRegularLocalRing x).mpr inferInstance
    exact (congrArg J.stalkOrder hx).symm.trans horder
  · exact (J.stalkOrder_eq_zero_iff p).mpr (h ∘ hm.mp)

end TauCeti.Toric.Fan
