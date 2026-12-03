/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.RayDivisor

import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.Point.Basic
import QPainleve.Geometry.Toric.Fan.Adjacency
import QPainleve.Geometry.Toric.Fan.Boundary.Ray.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Ray components of the toric boundary

Over a Noetherian domain the rays index the irreducible components of the reduced boundary.
Two components meet exactly when their rays lie in a common cone.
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
  rw [Closeds.coe_mk, ← Φ.support_toricBoundaryIdeal R inferInstance,
    Φ.support_toricBoundaryIdeal_eq_iUnion_closure R hΦ inferInstance]
  exact Set.subset_iUnion (fun r : Φ.Ray ↦ closure {(Φ.rayBoundaryChartPoint (R := R) hΦ r).val}) ρ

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

variable [Nonempty Φ.cones]

local notation "boundary" => Φ.toricBoundaryIdeal R inferInstance

/-- Distinct rays give incomparable closed subsets of the reduced boundary. -/
@[simp]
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
