/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Finite.FiberOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The multiplicity of a marked ray -/

public noncomputable section

namespace Function.FiberOrder

variable {I N : Type*} {v : I → N} (s : FiberOrder v)

/-- Sum of the successive quotient ranks on one ray. -/
def multiplicity (r : I → ℕ) (ρ : Set.range v) : ℕ := ∑ l, r (s ρ l).val

theorem multiplicity_def (r : I → ℕ) (ρ : Set.range v) :
    s.multiplicity r ρ = ∑ l, r (s ρ l).val := by rfl

/-- The order-independent fibre sum of ranks. -/
theorem multiplicity_eq_sum (r : I → ℕ) (ρ : Set.range v)
    [Fintype {i // v i = ρ.val}] :
    s.multiplicity r ρ = ∑ i : {i // v i = ρ.val}, r i.val :=
  (s ρ).sum_comp (fun i ↦ r i.val)

/-- A single positive rank on this ray suffices, even if all other ranks vanish. -/
theorem multiplicity_pos (r : I → ℕ) (ρ : Set.range v)
    (h : ∃ i : {i // v i = ρ.val}, 0 < r i.val) :
    0 < s.multiplicity r ρ := by
  obtain ⟨i, hi⟩ := h
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨(s ρ).symm i, Finset.mem_univ _, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hi

variable [Fintype I] [Fintype (Set.range v)]

@[simp] theorem sum_multiplicity (r : I → ℕ) :
    ∑ ρ, s.multiplicity r ρ = ∑ i, r i := s.sum r

/-- Balancing survives grouping coincident labels, without any
ordering hypothesis between different rays. -/
theorem sum_multiplicity_smul [AddCommMonoid N] (r : I → ℕ) :
    ∑ ρ, s.multiplicity r ρ • ρ.val =
      Fintype.linearCombination ℕ v r := by
  rw [Fintype.linearCombination_apply, ← s.sum (fun i ↦ r i • v i)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [multiplicity, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [(s ρ l).property]

/-- The multiplicities of a nonnegative lattice relation are balanced. -/
theorem balance [AddCommGroup N] (d : (Fintype.linearCombination ℤ v).ker)
    (hd : ∀ i, 0 ≤ d.val i) :
    ∑ ρ, s.multiplicity (fun i ↦ (d.val i).toNat) ρ • ρ.val = 0 := by
  rw [sum_multiplicity_smul, Fintype.linearCombination_apply]
  rw [← show Fintype.linearCombination ℤ v d.val = 0 from d.property,
    Fintype.linearCombination_apply]
  simp only [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg (hd _)]

end Function.FiberOrder
