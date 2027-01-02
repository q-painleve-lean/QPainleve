/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
import QPainleve.RingTheory.LaurentSeries.Rescale.Span

/-! # Extending cyclic steps to power series spans -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {p : Rˣ} {F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}

local notation "z" => coordinate R M

/-- Extending scalars inside a punctured module preserves the cyclic
conditions. No finiteness or spanning condition on the step is required. -/
theorem span_powerSeries {P : Submodule R M}
    (c : HasCyclicStep (coordinate R M) F m a u v P)
    (hF : ∀ b : R⸨X⸩, ∀ x, F (b • x) = rescale p b • F x) :
    HasCyclicStep z F m a u v ((span R⟦X⟧ (P : Set M)).restrictScalars R) := by
  refine c.transport (f := fun S ↦ (span R⟦X⟧ (S : Set M)).restrictScalars R)
    (fun _ _ h ↦ restrictScalars_mono _ (span_mono h)) ?_ ?_
  · intro S
    simpa only [Set.image_id, coe_pointwise_smul] using
      span_image_smul_coordinate (R := R) (S := R) (b := (id : M → M)) (fun _ ↦ rfl) S
  · intro S
    simpa only [Set.image_id, coe_pointwise_smul] using
      span_image_smul_rescale (F := F) (G := F) (b := (id : M → M)) hF (fun _ ↦ rfl) S

end QPainleve.ToricQConnection.HasCyclicStep
