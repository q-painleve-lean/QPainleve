/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Shift
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
import QPainleve.Order.Int

/-! # Simultaneous principal parts on the rows raised by a shift -/

public section

open Function

namespace Submodule

variable {ι κ R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {d : ι → ℤ}

/-- Approximation at one cut propagates along a surjective endomorphism.
One can select any finite family of rows with nonnegative increments.
Only on stationary rows must the new cut be no tighter than the old one. -/
theorem surjective_filtrationDiagonal_of_nonneg_shift [Finite κ]
    (hd : Surjective (filtrationDiagonal F d)) {e : κ → ι} (he : Injective e)
    (ha : ∀ i, Antitone (F (e i))) {T : Module.End R M} (ht : Surjective T)
    {b : κ → ℤ} (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i n, (F (e i) n).map T ≤ F (e i) (n + b i))
    (c : κ → ℤ) (hc : ∀ i, b i = 0 → c i ≤ d (e i)) :
    Surjective (filtrationDiagonal (fun i ↦ F (e i)) c) := by
  obtain ⟨n, hn⟩ := Int.exists_forall_sub_mul_le (l := c) (c := d ∘ e)
    (b := fun i ↦ (b i).natAbs) (fun i h ↦ hc i (Int.natAbs_eq_zero.mp h))
  rw [filtrationDiagonal_def, surjective_pi_mkQ_iff_exists_sub_mem] at hd ⊢
  intro x
  have ht' : Surjective (T ^ n) := by
    simpa only [FunLike.coe_pow_eq_iterate] using ht.iterate n
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice fun i ↦ ht' (x i)
  obtain ⟨y, hy⟩ := hd (Function.extend e z 0)
  refine ⟨(T ^ n) y, fun i ↦ ?_⟩
  have h := hy (e i)
  rw [he.extend_apply] at h
  have hi := hn n le_rfl i
  simp only [Int.natCast_natAbs, abs_of_nonneg (hb i), Function.comp_apply] at hi
  rw [← hz, ← map_sub]
  exact ha i (show c i ≤ d (e i) + n * b i by omega) (Module.End.pow_mem_shift (hs i) h n)

end Submodule
