/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Over
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import QPainleve.Algebra.MvPolynomial.LocalOrder
import QPainleve.AlgebraicGeometry.IdealSheaf.Stalk
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.BaseChange.FiniteType
import QPainleve.Geometry.Toric.BaseChange.Point.Basic
import QPainleve.Geometry.Toric.Fan.Ray
import QPainleve.Geometry.Toric.Fan.Adjacency
import QPainleve.Geometry.Toric.Fan.Boundary.Ray.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Ray components of the toric boundary

Over a Noetherian domain the rays index the irreducible components of the reduced boundary.
Two components meet exactly when their rays lie in a common cone. At every base point the
distinguished section of a cone has multiplicity one on precisely its ray components,
and zero on the others. Over a regular domain the ray components are regular schemes.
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
  have : IsProper (Φ.finiteFanScheme R ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (Φ.finiteFanSchemeToSpec R))
  exact Scheme.IdealSheafData.isProper_over _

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

/-- If two ray divisors have no common cone, their scheme-theoretic intersection is empty. -/
theorem sup_rayDivisorIdeal_eq_top (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ τ : Φ.Ray}
    (h : ¬ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) :
    Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ = ⊤ := by
  apply ext_of_comap_openCover (Φ.affineChartOpenCover R)
  intro σ
  rw [comap_top]
  change (Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ).comap (Φ.affineChartι R σ) = ⊤
  rcases not_and_or.mp (fun hh ↦ h ⟨σ, hh⟩) with hρ | hτ
  · simp [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ hρ]
  · simp [Φ.comap_rayDivisorIdeal_eq_top R hΦ τ σ hτ]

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
  let e := asIso q.toImage ≪≫ eqToIso (congrArg subscheme hker) ≪≫ (D).comapIso j
  let g := e.hom ≫ Limits.pullback.snd j (D).subschemeι
  have hg : g ≫ (D).subschemeι = q ≫ j := by
    dsimp only [g, e, Iso.trans_hom, eqToIso.hom]
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
    simp only [Category.assoc, comapIso_hom_fst_assoc,
      ← eqToHom_naturality_assoc Scheme.IdealSheafData.subschemeι hker]
    simp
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

/-- Every ray divisor of a regular fan has stalk order at most one at every point
over a Noetherian domain. On a regular cone chart its local equation is a polynomial variable. -/
theorem stalkOrder_rayDivisor_le_one (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) (p : Φ.finiteFanScheme R) :
    (Φ.rayDivisorIdeal R hΦ ρ).stalkOrder p ≤ 1 := by
  obtain ⟨σ, x, rfl⟩ := Φ.exists_affineChartι_apply_eq R p
  let j := Φ.affineChartι R σ
  rw [← stalkOrder_comap_of_isIso_stalkMap _ j]
  by_cases h : ρ.toCone ≤ σ
  · let hσ := Φ.isToricCone σ.property
    let r := ρ.toToricRay Φ σ h
    obtain ⟨l, b, hb⟩ := (isRegular_iff.mp hΦ _ σ.property).exists_basis_sum
    let g := (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).commRingCatIsoToRingEquiv
    let e := g.trans (affineChartRingEquivMvPolynomial Φ.lattice hσ hb R).toRingEquiv
    let X := affineChart R Φ.lattice σ.val
    let E := (equivOfIsAffine (X := X)).toRingEquiv
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ h,
      rayChartIdeal_eq_span_rayCoordinate _ _ _ _ hb, Ideal.map_span, Set.image_singleton,
      stalkOrder_eq_orderAt _ ⟨⊤, isAffineOpen_top X⟩ x trivial]
    change (E (E.symm _)).orderAt _ ≤ 1
    rw [E.apply_symm_apply]
    apply _root_.MvPolynomial.orderAt_span_singleton_le_one_of_coordinate e _ r
    change affineChartRingEquivMvPolynomial Φ.lattice hσ hb R (g (g.symm _)) =
      _root_.MvPolynomial.X r
    rw [g.apply_symm_apply, affineChartRingEquivMvPolynomial_rayCoord]
  · rw [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, stalkOrder_top]
    exact bot_le

open Classical in
/-- Over a Noetherian domain a ray divisor has multiplicity one at each point of the
distinguished section of a cone containing the ray, and multiplicity zero otherwise. -/
theorem stalkOrder_rayDivisor_distinguishedPoint (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hΦ : Φ.IsRegular)
    (σ : Φ.cones) (ρ : Φ.Ray) (z : Spec (.of R)) :
    (Φ.rayDivisorIdeal R hΦ ρ).stalkOrder (Φ.distinguishedSection (R := R) σ z) =
      if ρ.toCone ≤ σ then 1 else 0 := by
  let p := Φ.distinguishedSection (R := R) σ z
  let J := Φ.rayDivisorIdeal R hΦ ρ
  have hm := Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ ρ z
  split_ifs with h
  · exact (Φ.stalkOrder_rayDivisor_le_one R hΦ ρ p).antisymm
      ((J.one_le_stalkOrder_iff p).mpr (hm.mpr h))
  · exact (J.stalkOrder_eq_zero_iff p).mpr (h ∘ hm.mp)

section Intersection

variable (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k]
  (Ω : Fan i) (hreg : Ω.IsRegular) (hN : Module.finrank ℤ N = 2) {α β : Ω.Ray}

include hreg hN in
private theorem eq_cone_of_two_rays (hne : α ≠ β) {σ σ' : Ω.cones}
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ)
    (hα' : α.toCone ≤ σ') (hβ' : β.toCone ≤ σ') : σ = σ' := by
  exact Subtype.ext ((cone_eq_sup_of_ray_ne_of_le hreg hN hne hα hβ).trans
    (cone_eq_sup_of_ray_ne_of_le hreg hN hne hα' hβ').symm)

include hN in
private theorem comap_sup_rayDivisorIdeal_eq_ker (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    (Ω.rayDivisorIdeal k hreg α ⊔ Ω.rayDivisorIdeal k hreg β).comap (Ω.affineChartι k σ) =
      (Spec.map (CommRingCat.ofHom
        (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) k).toRingHom)).ker := by
  classical
  let r := α.toToricRay Ω σ hα
  let t := β.toToricRay Ω σ hβ
  have hpair : ({r, t} : Set (ToricRay σ.val)) = Set.univ :=
    Ω.toricRays_eq_pair ((isRegular_iff.1 hreg) _ σ.property) hN hne hα hβ
  have hcard : Nat.card (ToricRay σ.val) = Module.finrank ℤ N :=
    (Ω.card_toricRay_eq_two_of_ray_ne_of_le hreg hN hne hα hβ).trans hN.symm
  let I := fun r ↦ rayChartIdeal Ω.lattice (Ω.isToricCone σ.property) r k
  have hsup : (⨆ u, I u) = I r ⊔ I t := by
    rw [← iSup_pair, hpair]
    simp
  rw [comap_sup, Ω.comap_rayDivisorIdeal_eq_ofIdealTop k hreg α σ hα,
    Ω.comap_rayDivisorIdeal_eq_ofIdealTop k hreg β σ hβ, Scheme.Hom.ker_Spec_map]
  let f := (Scheme.ΓSpecIso (.of (affineChartRing k Ω.lattice σ.val))).inv.hom
  let e := (equivOfIsAffine (X := affineChart k Ω.lattice σ.val)).symm.toOrderIso
  -- On the affine chart, ideals of global sections compute ideal sheaves and their sup.
  change e ((I r).map f) ⊔ e ((I t).map f) =
    e ((RingHom.ker (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) k).toRingHom).map f)
  rw [← e.map_sup, ← Ideal.map_sup, ← hsup,
    iSup_rayChartIdeal_eq_ker_facePointAlgebraHom k Ω.lattice _
      (isRegular_iff.1 hreg _ σ.property) hcard]

include hN in
/-- The scheme-theoretic intersection of distinct ray divisors in a common cone is the
distinguished section of that cone. -/
theorem sup_rayDivisorIdeal_eq_ker_distinguishedSection (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    Ω.rayDivisorIdeal k hreg α ⊔ Ω.rayDivisorIdeal k hreg β =
      (Ω.distinguishedSection (R := k) σ).ker := by
  rw [Ω.distinguishedSection_def (R := k)]
  let J := Ω.rayDivisorIdeal k hreg α ⊔ Ω.rayDivisorIdeal k hreg β
  let j := Ω.affineChartι k σ
  have hsupport : (J.support : Set (Ω.finiteFanScheme k)) ⊆ Set.range j := by
    intro x hx
    obtain ⟨σ', y, rfl⟩ := Ω.exists_affineChartι_apply_eq k x
    suffices σ' = σ by subst σ'; exact ⟨y, rfl⟩
    have hy : y ∈ (J.comap (Ω.affineChartι k σ')).support := by
      rwa [support_comap]
    by_contra hne'
    have hmiss : ¬ (α.toCone ≤ σ' ∧ β.toCone ≤ σ') :=
      fun hh ↦ hne' (eq_cone_of_two_rays Ω hreg hN hne hh.1 hh.2 hα hβ)
    rcases not_and_or.mp hmiss with h | h
    · simp only [J, comap_sup, Ω.comap_rayDivisorIdeal_eq_top k hreg α σ' h, top_sup_eq,
        support_top] at hy
      exact hy
    · simp only [J, comap_sup, Ω.comap_rayDivisorIdeal_eq_top k hreg β σ' h, sup_top_eq,
        support_top] at hy
      exact hy
  let f := IsOpenImmersion.lift j J.subschemeι (by rwa [range_subschemeι])
  have hf : f ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have hj : J = (J.comap j).map j := by
    rw [← J.ker_subschemeι, ← hf, Scheme.Hom.ker_comp, comap_map_of_isOpenImmersion]
  refine hj.trans ?_
  rw [comap_sup_rayDivisorIdeal_eq_ker k Ω hreg hN hne σ hα hβ, map_ker]

end Intersection

end TauCeti.Toric.Fan
