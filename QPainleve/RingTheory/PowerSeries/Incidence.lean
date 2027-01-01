/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.RingTheory.PowerSeries.BaseChange

/-!
# Testing incidence on power series spans

For a target quotient supported at the origin the preimage of a
transported power series bound is exactly the ordinary scalar extension
of the original bound. This tests maps of transported source bounds even
when neither ambient module is obtained by ordinary scalar extension.
-/

public section

open scoped TensorProduct PowerSeries
open Submodule LinearMap

namespace IsBaseChange

variable {R S N N' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [IsScalarTower R R⟦X⟧ N]
    [AddCommGroup N'] [Module S N'] [Module R⟦X⟧ N'] [Module S⟦X⟧ N']
    [IsScalarTower S S⟦X⟧ N'] [IsScalarTower R⟦X⟧ S⟦X⟧ N']
    {f : N →ₗ[R⟦X⟧] N'} (hf : IsBaseChange S⟦X⟧ f)
    {e : S ⊗[R] N →ₗ[S] N'} (he : ∀ y, e (1 ⊗ₜ[R] y) = f y)
    {V : Submodule R⟦X⟧ N}
    (ht : Module.IsTorsion' (N ⧸ V) (Submonoid.powers (PowerSeries.X : R⟦X⟧)))

include hf he ht

/-- The coefficient comparison detects membership in the extended bound,
including arbitrary sums of pure tensors. -/
theorem mem_baseChange_iff_mem_span_image_of_isTorsion'_X (y : S ⊗[R] N) :
    y ∈ (V.restrictScalars R).baseChange S ↔ e y ∈ span S⟦X⟧ (f '' V) := by
  have h := hf.comap_span_image_eq_of_isTorsion'_X (j := LinearMap.id)
    (TensorProduct.isBaseChange R N S) (j' := e) he ht (by simp)
  rw [comap_id] at h
  change _ ↔ y ∈ ((span S⟦X⟧ (f '' V)).restrictScalars S).comap e
  rw [h, Submodule.baseChange_eq_span]
  rfl

variable {M M' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module S⟦X⟧ M']

/-- For a compatible square one can test incidence on the ordinary
tensor products. The source comparison only has to generate the
chosen bound, and the square only has to commute there. -/
theorem map_baseChange_le_iff_map_span_image_le_of_isTorsion'_X
    (U : Submodule R M) (g : M → M') (a : S ⊗[R] M →ₗ[S] S ⊗[R] N)
    (b : M' →ₗ[S⟦X⟧] N') (h : ∀ x ∈ U, b (g x) = e (a (1 ⊗ₜ[R] x))) :
    (U.baseChange S).map a ≤ (V.restrictScalars R).baseChange S ↔
      (span S⟦X⟧ (g '' U)).map b ≤ span S⟦X⟧ (f '' V) := by
  rw [map_le_iff_le_comap, baseChange_le_iff_le_comap, map_le_iff_le_comap,
    span_le, Set.image_subset_iff]
  change (∀ ⦃x⦄, x ∈ U → a (1 ⊗ₜ[R] x) ∈ (V.restrictScalars R).baseChange S) ↔
    ∀ ⦃x⦄, x ∈ U → b (g x) ∈ span S⟦X⟧ (f '' V)
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [h x hx, hf.mem_baseChange_iff_mem_span_image_of_isTorsion'_X he ht]

end IsBaseChange
