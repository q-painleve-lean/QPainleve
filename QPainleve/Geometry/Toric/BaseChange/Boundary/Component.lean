/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.RayDivisor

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
  rw [rayDivisorIdeal_def R, ← le_support_iff_le_vanishingIdeal, ← SetLike.coe_subset_coe,
    Closeds.coe_mk, Φ.support_toricBoundaryIdeal_eq_iUnion_closure R hΦ]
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

/-- The ambient image of a ray component is the support of its ray divisor. -/
private theorem Ray.image_range_rayDivisorToBoundary_subschemeι :
    (D).subschemeι '' Set.range (ρ.rayDivisorToBoundary R hΦ) =
      ((Φ.rayDivisorIdeal R hΦ ρ).support : Set (Φ.finiteFanScheme R)) := by
  rw [← Set.range_comp]
  -- The underlying map of a composite of schemes is the composite of the underlying maps.
  change Set.range (ρ.rayDivisorToBoundary R hΦ ≫ (D).subschemeι) = _
  rw [ρ.rayDivisorToBoundary_subschemeι R hΦ, range_subschemeι]

/-- A boundary point is on a ray component exactly when its ambient point is on the ray divisor. -/
theorem Ray.mem_range_rayDivisorToBoundary_iff (x : (D).subscheme) :
    x ∈ Set.range (ρ.rayDivisorToBoundary R hΦ) ↔
      (D).subschemeι x ∈ ((Φ.rayDivisorIdeal R hΦ ρ).support : Set (Φ.finiteFanScheme R)) := by
  rw [← ρ.image_range_rayDivisorToBoundary_subschemeι R hΦ]
  exact ((D).subschemeι.isClosedEmbedding.injective.mem_set_image).symm

/-- The closed ray components cover the reduced toric boundary. -/
theorem iUnion_range_rayDivisorToBoundary :
    ⋃ ρ : Φ.Ray, Set.range (ρ.rayDivisorToBoundary R hΦ) = Set.univ := by
  apply Set.image_injective.mpr (D).subschemeι.isClosedEmbedding.injective
  simp only [Set.image_iUnion, Ray.image_range_rayDivisorToBoundary_subschemeι,
    coe_support_rayDivisorIdeal, Set.image_univ, range_subschemeι]
  exact (Φ.support_toricBoundaryIdeal_eq_iUnion_closure R hΦ inferInstance).symm

end NonemptyFan

variable [Nonempty Φ.cones]

local notation "boundary" => Φ.toricBoundaryIdeal R inferInstance

/-- Distinct rays give incomparable closed subsets of the reduced boundary. -/
@[simp]
theorem range_rayDivisorToBoundary_subset_iff (ρ τ : Φ.Ray) :
    Set.range (ρ.rayDivisorToBoundary R hΦ) ⊆ Set.range (τ.rayDivisorToBoundary R hΦ) ↔
      ρ = τ := by
  rw [← Set.image_subset_image_iff (boundary).subschemeι.isClosedEmbedding.injective,
    ρ.image_range_rayDivisorToBoundary_subschemeι R hΦ,
    τ.image_range_rayDivisorToBoundary_subschemeι R hΦ,
    Φ.coe_support_rayDivisorIdeal R hΦ, Φ.coe_support_rayDivisorIdeal R hΦ]
  constructor
  · intro h
    have hs : (Φ.rayBoundaryChartPoint (R := R) hΦ τ).val ⤳
        (Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val :=
      specializes_iff_mem_closure.mpr (h (subset_closure (Set.mem_singleton _)))
    exact Φ.rayBoundaryChartPoint_injective hΦ (CodimensionOnePoint.eq_of_specializes hs).symm
  · rintro rfl
    exact Set.Subset.rfl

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
@[simp]
theorem range_rayDivisorToBoundary_inter_nonempty_iff (ρ τ : Φ.Ray) :
    (Set.range (ρ.rayDivisorToBoundary R hΦ) ∩
      Set.range (τ.rayDivisorToBoundary R hΦ)).Nonempty ↔
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ := by
  rw [← Set.image_nonempty (f := (boundary).subschemeι),
    Set.image_inter (boundary).subschemeι.isClosedEmbedding.injective,
    ρ.image_range_rayDivisorToBoundary_subschemeι R hΦ,
    τ.image_range_rayDivisorToBoundary_subschemeι R hΦ]
  constructor
  · rintro ⟨x, hx, hy⟩
    by_contra hn
    have hx' : x ∈ ((Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ).support : Set _) := by
      rw [support_sup, Closeds.coe_inf]
      exact ⟨hx, hy⟩
    rw [Φ.sup_rayDivisorIdeal_eq_top R hΦ hn, support_top] at hx'
    exact hx'
  · rintro ⟨σ, hρ, hτ⟩
    let η := genericPoint (Spec (.of R))
    exact ⟨Φ.distinguishedSection (R := R) σ η,
      (Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ ρ η).mpr hρ,
      (Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ τ η).mpr hτ⟩

end Domain

end TauCeti.Toric.Fan
