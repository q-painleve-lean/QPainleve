/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Denominator.Basic
import TauCeti.Algebra.Module.Filtration.Jump

/-!
# Testing scalar filtrations with polynomial denominators

If the endomorphism acts by a scalar on each grade, a polynomial taking
unit values at those scalars detects membership. Conversely, to represent
every jet modulo a cut it suffices to clear each grade below that cut.
Neither argument needs a separated filtration.
-/

public section

open Polynomial TauCeti

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {T : Module.End R M} {c : ℤ → R}
    {x : M} {l n : ℤ}

/-- Membership at a cut is unchanged by applying a polynomial taking
unit values on the intervening grades. Only a lower bound for the
given element is needed. The action at the cut need only preserve the step. -/
theorem aeval_mem_iff_of_isUnit_eval (ha : Antitone F) (hx : x ∈ F l)
    (hn : F n ≤ (F n).comap T)
    (ht : ∀ j, l ≤ j → j < n → ∀ y ∈ F j, T y - c j • y ∈ F (j + 1))
    {p : R[X]} (hp : ∀ j, l ≤ j → j < n → IsUnit (p.eval (c j))) :
    aeval T p x ∈ F n ↔ x ∈ F n := by
  constructor
  · intro hm
    by_contra hne
    obtain ⟨j, hj, hj', h⟩ := exists_hasFiltrationJump_of_mem_of_notMem ha hx hne
    obtain ⟨hy, hy'⟩ := hasFiltrationJump_iff.mp h
    apply hy'
    apply ((F (j + 1)).smul_mem_iff_of_isUnit (hp j hj hj')).mp
    exact ((F (j + 1)).sub_mem_iff_right (ha (by omega : j + 1 ≤ n) hm)).mp
      (aeval_sub_eval_smul_mem (ha (by omega)) (ht j hj hj') p hy)
  · exact fun hz ↦ aeval_apply_smul_mem_of_le_comap hz p T hn

/-- A polynomial invertible at zero preserves and reflects every step
of an exhaustive filtration strictly raised by the endomorphism. -/
theorem aeval_mem_iff_of_isUnit_eval_zero (ha : Antitone F) (hex : ⨆ j, F j = ⊤)
    (ht : ∀ j, (F j).map T ≤ F (j + 1)) {p : R[X]} (hp : IsUnit (p.eval 0)) (x : M) (n : ℤ) :
    aeval T p x ∈ F n ↔ x ∈ F n := by
  obtain ⟨l, hx⟩ := (Submodule.mem_iSup_of_directed F ha.directed_le (x := x)).mp
    (by rw [hex]; exact Submodule.mem_top)
  exact aeval_mem_iff_of_isUnit_eval (c := fun _ ↦ 0) ha hx
    (fun _ hy ↦ ha (by omega : n ≤ n + 1) (ht n (Submodule.mem_map_of_mem hy)))
    (fun j _ _ _ hy ↦ by
      simpa only [zero_smul, sub_zero] using ht j (Submodule.mem_map_of_mem hy))
    (fun _ _ _ ↦ hp)

end Module.End

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {T : Module.End R M} {c : ℤ → R}
    {H : Submodule R M} {n : ℤ}

/-- Every class modulo a cut has a representative in `H` if each element
of a lower step can be moved into `H` by a polynomial acting by a unit
on that grade. The polynomial may vary with both the step and the element. -/
theorem sup_eq_top_of_exists_aeval_mem (ha : Antitone F) (hex : ⨆ j, F j = ⊤)
    (ht : ∀ j, j < n → ∀ y ∈ F j, T y - c j • y ∈ F (j + 1))
    (h : ∀ j, j < n → ∀ x ∈ F j, ∃ p : R[X], IsUnit (p.eval (c j)) ∧ aeval T p x ∈ H) :
    F n ⊔ H = ⊤ := by
  refine top_unique (hex ▸ iSup_le fun j ↦ ?_)
  induction j using Int.inductionOn' (b := n) with
  | zero => exact le_sup_left
  | succ j hj _ => exact (ha (by omega : n ≤ j + 1)).trans le_sup_left
  | pred j hj ih =>
    intro x hx
    obtain ⟨p, hp, hm⟩ := h (j - 1) (by omega) x hx
    apply ((F n ⊔ H).smul_mem_iff_of_isUnit hp).mp
    apply ((F n ⊔ H).sub_mem_iff_right (show aeval T p x ∈ F n ⊔ H from mem_sup_right hm)).mp
    apply ih
    simpa only [sub_add_cancel] using
      Module.End.aeval_sub_eval_smul_mem (ha (by omega)) (ht (j - 1) (by omega)) p hx

end Submodule
