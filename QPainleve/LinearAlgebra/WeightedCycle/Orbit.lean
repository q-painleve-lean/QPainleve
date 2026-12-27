/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.WeightedCycle.Orbit

/-!
# One-coordinate obstructions for a weighted shift

A function supported at one position has only one nonzero orbit component
in the cokernel. Choose the supported position as its own representative.
-/

public section

namespace Module.End

/-- Suppose `T` moves the coordinate at `i` to `i + t` by a linear map, and
`S i` acts at `i` after a full turn. The equation `x - T x = Pi.single p y`
is solvable exactly when the return difference at `p` has `y` in its range.
Only the translation step needs finite order. -/
theorem single_mem_range_sub_shift_iff
    {G K V : Type*} [AddGroup G] [Ring K] [DecidableEq G] [AddCommGroup V] [Module K V]
    (t : G) (ht : IsOfFinAddOrder t) (T : Module.End K (G → V))
    (hT : ∀ i, ∃ A : Module.End K V, ∀ x, T x (i + t) = A (x i))
    (S : G → Module.End K V) (hS : ∀ x i, (T ^ addOrderOf t) x i = S i (x i))
    (p : G) (y : V) :
    Pi.single p y ∈ Set.range (fun x ↦ x - T x) ↔ y ∈ LinearMap.range (S p - 1) := by
  classical
  let Q := G ⧸ AddSubgroup.zmultiples t
  let j : Q := p
  let σ : Q → G := Function.update Quotient.out j p
  have hσ : Function.LeftInverse (fun i : G ↦ (i : Q)) σ := by
    intro k
    simp only [σ, Function.update_apply]
    split
    · exact Eq.symm (by assumption : k = j)
    · exact Quotient.out_eq k
  have he := orbitCokerEquiv_symm_apply t ht σ hσ T hT (S ∘ σ)
    (fun x k ↦ hS x (σ k)) (Pi.single j y)
  rw [Function.ExtendByZero.linearMap_single K hσ.injective, show σ j = p by simp [σ]] at he
  change Pi.single p y ∈ LinearMap.range (1 - T) ↔ _
  rw [← neg_sub T 1, LinearMap.range_neg, ← Submodule.Quotient.mk_eq_zero, ← he,
    LinearEquiv.map_eq_zero_iff, funext_iff]
  constructor
  · intro h
    simpa [Function.comp_def, σ] using h j
  · intro h k
    by_cases hk : k = j
    · subst k
      simpa [Function.comp_def, σ] using (Submodule.Quotient.mk_eq_zero _).mpr h
    · simp [Pi.single_eq_of_ne hk]

end Module.End
