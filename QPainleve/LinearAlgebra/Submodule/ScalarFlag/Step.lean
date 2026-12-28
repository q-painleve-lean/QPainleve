/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-! # Single steps and local changes in a scalar flag -/

public section

open Module

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

/-- A single inclusion with scalar action on its finite projective quotient.
The lower submodule need not be invariant in isolation. -/
@[mk_iff] structure IsScalarStep (T : End R M) (a : R) (r : ℕ) (U V : Submodule R M) : Prop where
  le : U ≤ V
  finite : Module.Finite R (V.Subquotient U)
  projective : Projective R (V.Subquotient U)
  rank : ∀ x, rankAtStalk (R := R) (V.Subquotient U) x = r
  scalar : ∀ x ∈ V, T x - a • x ∈ U

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}

/-- The flag condition is local in successive pairs once the endpoints
are specified. -/
theorem isScalarFlag_iff_forall_step :
    IsScalarFlag T c d Q P F ↔ F 0 = Q ∧ F (Fin.last n) = P ∧
      ∀ k : Fin n, IsScalarStep T (c k) (d k) (F k.castSucc) (F k.succ) := by
  constructor
  · intro h
    exact ⟨h.first, h.last, fun k ↦ ⟨h.monotone k.castSucc_le_succ, h.finite k,
      h.projective k, h.rank k, h.scalar k⟩⟩
  · rintro ⟨h₀, hn, h⟩
    exact ⟨h₀, hn, Fin.monotone_iff_le_succ.mpr (fun k ↦ (h k).le), fun k ↦ (h k).finite,
      fun k ↦ (h k).projective, fun k ↦ (h k).rank, fun k ↦ (h k).scalar⟩

namespace IsScalarFlag

variable (H : IsScalarFlag T c d Q P F) {i j : Fin n} (hij : i.succ = j.castSucc)

include H hij

/-- The two successive steps sharing a specified intermediate stage. -/
theorem adjacent :
    IsScalarStep T (c i) (d i) (F i.castSucc) (F i.succ) ∧
      IsScalarStep T (c j) (d j) (F i.succ) (F j.succ) := by
  have hf := (isScalarFlag_iff_forall_step.mp H).2.2
  exact ⟨hf i, by rw [hij]; exact hf j⟩

/-- Only the two changed inclusions need to be checked when updating
the middle stage and transposing the two labels with their ranks. -/
theorem update_swap_iff (L : Submodule R M) :
    IsScalarFlag T (c ∘ Equiv.swap i j) (d ∘ Equiv.swap i j) Q P (Function.update F i.succ L) ↔
      IsScalarStep T (c j) (d j) (F i.castSucc) L ∧ IsScalarStep T (c i) (d i) L (F j.succ) := by
  have hn : j.succ ≠ i.succ := by rw [hij]; exact j.castSucc_lt_succ.ne'
  constructor
  · intro h
    simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Function.update_self, Function.update_of_ne i.castSucc_lt_succ.ne,
      Function.update_of_ne hn] using h.adjacent hij
  rintro ⟨h₁, h₂⟩
  have h := (isScalarFlag_iff_forall_step.mp H).2.2
  rw [isScalarFlag_iff_forall_step, Function.update_of_ne (Fin.succ_ne_zero i).symm,
    Function.update_of_ne (by rw [hij]; exact j.castSucc_lt_last.ne' : Fin.last n ≠ i.succ)]
  refine ⟨H.first, H.last, fun k ↦ ?_⟩
  by_cases hi : k = i
  · subst k
    simpa only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self,
      Function.update_of_ne i.castSucc_lt_succ.ne] using h₁
  by_cases hj : k = j
  · subst k
    rw [← hij, Function.update_self, Function.update_of_ne hn]
    simpa only [Function.comp_apply, Equiv.swap_apply_right] using h₂
  rw [Function.update_of_ne (by rw [hij]; simpa using hj : k.castSucc ≠ i.succ),
    Function.update_of_ne (by simpa using hi : k.succ ≠ i.succ)]
  simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj] using h k

end IsScalarFlag

end Submodule
