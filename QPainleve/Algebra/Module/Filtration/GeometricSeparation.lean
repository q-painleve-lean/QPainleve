/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection.Basic
public import QPainleve.LinearAlgebra.End.TwistedCommute.BaseChange
public import QPainleve.LinearAlgebra.End.TwistedCommute.Determinant

/-!
# Joint separation at a field-valued point

The intersection is taken after extending the steps. There is no
assumption that a prior intersection is preserved by base change.
-/

public section

namespace Submodule

open TensorProduct

variable {ι : Type*} {K : Type*} [Field K]

/-- Over a field even inclusions and injective operators suffice.
Only one of the simultaneous bounds needs to be finite-dimensional. -/
theorem iInf_iInf_eq_bot_of_injective_twisted_shifts
    {V : Type*} [AddCommGroup V] [Module K V]
    {F : ι → ℤ → Submodule K V} {B U : Module.End K V} {q : K} {b u : ι → ℤ}
    (hq : ¬ IsOfFinOrder q)
    (hb : Set.InjOn B (↑(⨅ i, ⨅ j, F i j) : Set V))
    (hu : Set.InjOn U (↑(⨅ i, ⨅ j, F i j) : Set V))
    (h : ∀ x ∈ ⨅ i, ⨅ j, F i j, B (U x) = q • U (B x))
    (hB : ∀ i j, (F i j).map B ≤ F i (j + b i))
    (hU : ∀ i j, (F i j).map U ≤ F i (j + u i))
    (l : ι → ℤ) [Module.Finite K (intersectionStep F l)] :
    (⨅ i, ⨅ j, F i j) = ⊥ := by
  have := isNoetherian_iInf_iInf_of_intersectionStep (F := F) l
  exact LinearMap.eq_bot_of_twisted_commute hb hu h
    (iInf_iInf_le_comap_of_shift hB) (iInf_iInf_le_comap_of_shift hU) hq

/-- Test separation directly on the extended filtrations at any field-valued point. -/
theorem iInf_iInf_baseChange_eq_bot_of_twisted_shifts
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Algebra R K]
    {F : ι → ℤ → Submodule R M} {B U : Module.End R M} {q : R} {b u : ι → ℤ}
    (hq : ¬ IsOfFinOrder (algebraMap R K q))
    (hb : Set.InjOn (B.baseChange K) ↑(⨅ i, ⨅ j, (F i j).baseChange K))
    (hu : Set.InjOn (U.baseChange K) ↑(⨅ i, ⨅ j, (F i j).baseChange K))
    (h : ∀ x, B (U x) = q • U (B x))
    (hB : ∀ i j, (F i j).map B ≤ F i (j + b i))
    (hU : ∀ i j, (F i j).map U ≤ F i (j + u i))
    (l : ι → ℤ) [Module.Finite K (intersectionStep (fun i j ↦ (F i j).baseChange K) l)] :
    (⨅ i, ⨅ j, (F i j).baseChange K) = ⊥ := by
  refine iInf_iInf_eq_bot_of_injective_twisted_shifts
    (F := fun i j ↦ (F i j).baseChange K) (B := B.baseChange K) (U := U.baseChange K)
    (b := b) (u := u) hq
    hb hu
    (fun x _ ↦ LinearMap.twisted_commute_baseChange K h x) ?_ ?_ l
  · intro i j
    rw [← baseChange_map]
    exact baseChange_mono _ (hB i j)
  · intro i j
    rw [← baseChange_map]
    exact baseChange_mono _ (hU i j)

end Submodule
