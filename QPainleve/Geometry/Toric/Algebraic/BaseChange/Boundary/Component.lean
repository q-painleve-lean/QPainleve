/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.RayDivisor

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

variable (R : Type u) [CommRing R] (ρ : Φ.Ray)

local notation "D" => Φ.boundaryIdealSheaf R

/-- The ray divisor is a closed subscheme of the toric boundary. -/
theorem boundaryIdealSheaf_le_rayIdealSheaf : D ≤ Φ.rayIdealSheaf R ρ := by
  rw [boundaryIdealSheaf_def]
  exact iInf_le _ ρ

/-- The closed immersion of a reduced ray component into the reduced toric boundary. -/
def Ray.rayDivisorToBoundary : (Φ.rayIdealSheaf R ρ).subscheme ⟶ (D).subscheme :=
  inclusion (boundaryIdealSheaf_le_rayIdealSheaf R ρ)

@[reassoc (attr := simp)]
theorem Ray.rayDivisorToBoundary_subschemeι :
    ρ.rayDivisorToBoundary R ≫ (D).subschemeι = (Φ.rayIdealSheaf R ρ).subschemeι :=
  inclusion_subschemeι _

instance Ray.isOver_rayDivisorToBoundary :
    (ρ.rayDivisorToBoundary R).IsOver (Spec (.of R)) where
  comp_over := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, ρ.rayDivisorToBoundary_subschemeι R,
      ← over_eq_subschemeι_comp]

instance Ray.isClosedImmersion_rayDivisorToBoundary :
    IsClosedImmersion (ρ.rayDivisorToBoundary R) :=
  inferInstanceAs (IsClosedImmersion (inclusion (boundaryIdealSheaf_le_rayIdealSheaf R ρ)))

variable [IsDomain R] [IsNoetherianRing R]

/-- The closed ray components cover the reduced toric boundary. -/
theorem iUnion_range_rayDivisorToBoundary :
    ⋃ ρ : Φ.Ray, Set.range (ρ.rayDivisorToBoundary R) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : (D).subschemeι x ∈ ((D).support : Set (Φ.finiteFanScheme R)) := by
    rw [← range_subschemeι]
    exact Set.mem_range_self _
  rw [Φ.coe_support_boundaryIdealSheaf_eq_iUnion_closure R, Set.mem_iUnion] at hx
  obtain ⟨ρ, hρ⟩ := hx
  rw [← Φ.coe_support_rayIdealSheaf R, ← range_subschemeι] at hρ
  obtain ⟨y, hy⟩ := hρ
  apply Set.mem_iUnion.mpr
  refine ⟨ρ, y, (D).subschemeι.isClosedEmbedding.injective ?_⟩
  simpa only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] using hy

local notation "boundary" => Φ.boundaryIdealSheaf R

omit [IsNoetherianRing R] in
/-- Distinct rays give incomparable closed subsets of the reduced boundary. -/
@[simp]
theorem range_rayDivisorToBoundary_subset_iff (ρ τ : Φ.Ray) :
    Set.range (ρ.rayDivisorToBoundary R) ⊆ Set.range (τ.rayDivisorToBoundary R) ↔
      ρ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Set.Subset.rfl⟩
  let η := genericPoint (Spec (.of R))
  have hp : Φ.distinguishedSection (R := R) ρ.toCone η ∈
      ((Φ.rayIdealSheaf R ρ).support : Set _) :=
    (Φ.distinguishedPoint_mem_support_rayDivisor_iff R ρ.toCone ρ η).2 le_rfl
  obtain ⟨x, hx⟩ := (range_subschemeι (Φ.rayIdealSheaf R ρ)).symm ▸ hp
  obtain ⟨y, hy⟩ := h (Set.mem_range_self x)
  have hy' := congrArg (boundary).subschemeι hy
  simp only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] at hy'
  have hτ : Φ.distinguishedSection (R := R) ρ.toCone η ∈
      ((Φ.rayIdealSheaf R τ).support : Set _) :=
    range_subschemeι (Φ.rayIdealSheaf R τ) ▸ Set.mem_range.mpr ⟨y, hy'.trans hx⟩
  apply Ray.primitiveGenerator_injective
  exact (τ.primitiveGenerator_eq_of_toCone_le_hull ρ.toCone_eq_hull_primitiveGenerator
    ρ.primitiveGenerator_isPrimitive
    ((Φ.distinguishedPoint_mem_support_rayDivisor_iff R ρ.toCone τ η).1 hτ)).symm

/-- The irreducible components of the reduced boundary are exactly the images of the
ray divisors. -/
theorem irreducibleComponents_toricBoundary :
    irreducibleComponents (boundary).subscheme =
      Set.range (fun ρ : Φ.Ray ↦ Set.range (ρ.rayDivisorToBoundary R)) := by
  let C (ρ : Φ.Ray) := Set.range (ρ.rayDivisorToBoundary R)
  have hc (ρ : Φ.Ray) : IsClosed (C ρ) :=
    (ρ.rayDivisorToBoundary R).isClosedEmbedding.isClosed_range
  have hi (ρ : Φ.Ray) : IsIrreducible (C ρ) := by
    simpa only [C, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ _).image (ρ.rayDivisorToBoundary R)
        (ρ.rayDivisorToBoundary R).continuous.continuousOn
  rw [TauCeti.irreducibleComponents_eq_setOf_maximal_mem (Set.finite_range C)
    (Set.forall_mem_range.mpr hc) (Set.forall_mem_range.mpr hi)
    ((Set.sUnion_range C).trans (iUnion_range_rayDivisorToBoundary R))]
  ext Z
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro ⟨ρ, rfl⟩
  refine ⟨Set.mem_range_self ρ, ?_⟩
  rintro _ ⟨τ, rfl⟩ h
  exact (range_rayDivisorToBoundary_subset_iff R ρ τ).mp h ▸ Set.Subset.rfl

/-- Rays index the irreducible components of the reduced toric boundary. -/
def rayEquivIrreducibleComponentsToricBoundary :
    Φ.Ray ≃ irreducibleComponents (boundary).subscheme :=
  Equiv.ofBijective
    (fun ρ ↦ ⟨Set.range (ρ.rayDivisorToBoundary R), by
      rw [irreducibleComponents_toricBoundary R]
      exact Set.mem_range_self ρ⟩)
    ⟨fun ρ τ h ↦ (range_rayDivisorToBoundary_subset_iff R ρ τ).mp (congrArg Subtype.val h).le,
      fun C ↦ by
        obtain ⟨ρ, hρ⟩ :=
          (Set.ext_iff.mp (irreducibleComponents_toricBoundary R) C.val).mp C.property
        exact ⟨ρ, Subtype.ext hρ⟩⟩

@[simp]
theorem coe_rayEquivIrreducibleComponentsToricBoundary (ρ : Φ.Ray) :
    (rayEquivIrreducibleComponentsToricBoundary R ρ : Set (boundary).subscheme) =
      Set.range (ρ.rayDivisorToBoundary R) := by
  rfl

omit [IsNoetherianRing R] in
/-- The images of two boundary ray divisors meet exactly when both rays lie in a common cone. -/
theorem range_rayDivisorToBoundary_inter_nonempty_iff (ρ τ : Φ.Ray) :
    (Set.range (ρ.rayDivisorToBoundary R) ∩
      Set.range (τ.rayDivisorToBoundary R)).Nonempty ↔
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ := by
  constructor
  · rintro ⟨x, hx, hy⟩
    by_contra hn
    have himage (r : Φ.Ray) (hr : x ∈ Set.range (r.rayDivisorToBoundary R)) :
        (boundary).subschemeι x ∈ ((Φ.rayIdealSheaf R r).support : Set _) := by
      obtain ⟨y, rfl⟩ := hr
      rw [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι, ← range_subschemeι]
      exact Set.mem_range_self y
    have hempty := Φ.sup_rayIdealSheaf_eq_top R hn
    have hx' : (boundary).subschemeι x ∈
        ((Φ.rayIdealSheaf R ρ ⊔ Φ.rayIdealSheaf R τ).support : Set _) := by
      rw [support_sup, Closeds.coe_inf]
      exact ⟨himage ρ hx, himage τ hy⟩
    rw [hempty, support_top] at hx'
    exact hx'
  · rintro ⟨σ, hρ, hτ⟩
    let η := genericPoint (Spec (.of R))
    let p := Φ.distinguishedSection (R := R) σ η
    have hp : p ∈ ((Φ.rayIdealSheaf R ρ).support : Set (Φ.finiteFanScheme R)) :=
      (Φ.distinguishedPoint_mem_support_rayDivisor_iff R σ ρ η).mpr hρ
    have hq : p ∈ ((Φ.rayIdealSheaf R τ).support : Set (Φ.finiteFanScheme R)) :=
      (Φ.distinguishedPoint_mem_support_rayDivisor_iff R σ τ η).mpr hτ
    obtain ⟨x, hx⟩ := (range_subschemeι (Φ.rayIdealSheaf R ρ)).symm ▸ hp
    obtain ⟨y, hy⟩ := (range_subschemeι (Φ.rayIdealSheaf R τ)).symm ▸ hq
    refine ⟨ρ.rayDivisorToBoundary R x, Set.mem_range_self _, y, ?_⟩
    apply (boundary).subschemeι.isClosedEmbedding.injective
    simpa only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] using hy.trans hx.symm

end TauCeti.Toric.Fan
