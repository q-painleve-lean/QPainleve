/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-! # Truncating a module exhausted by increasing submodules

Suppose an operator raises the bound by one and the first stage generates
the quotient by its image. A bound of at least n then suffices for the
quotient by its nth power. The inverse image condition identifies the
relations already visible in that stage.
-/

public noncomputable section

namespace Submodule

section
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {U : ℕ → Submodule R M} {T : Module.End R M}
  (hu : Monotone U) (ht : ∀ n, (U n).map T ≤ U (n + 1))

local notation "H" => (⨆ n, U n)

/-- A two-term recurrence from the first stage implies generation modulo
the operator. -/
theorem iSup_le_sup_map_of_recurrence
    (hr : ∀ n, U (n + 2) ≤ U (n + 1) ⊔ (U (n + 1)).map T) (hu : Monotone U) :
    H ≤ U 1 ⊔ (H).map T := by
  apply iSup_le
  intro n
  induction n with
  | zero => exact (hu (by decide : 0 ≤ 1)).trans le_sup_left
  | succ n ih =>
    cases n with
    | zero => exact le_sup_left
    | succ n =>
      exact (hr n).trans (sup_le ih ((map_mono (le_iSup U _)).trans le_sup_right))

include ht in
/-- Iteration raises the filtration bound by at most the exponent. -/
theorem map_pow_le_add (n k : ℕ) : (U n).map (T ^ k) ≤ U (n + k) := by
  rintro _ ⟨x, hx, rfl⟩
  exact Module.End.pow_apply_mem_of_map_le ht hx k

include ht in
/-- Every power preserves the union of the stages. -/
theorem map_iSup_pow_le (k : ℕ) : (H).map (T ^ k) ≤ H := by
  rw [map_iSup]
  exact iSup_le fun i ↦ (map_pow_le_add ht i k).trans (le_iSup U _)

variable (hg : (⨆ n, U n) ≤ U 1 ⊔ (⨆ n, U n).map T)
  (hp : ∀ n, (⨆ j, U j) ⊓ (U (n + 1)).comap T ≤ U n)

include hu ht hg in
/-- Representatives modulo the kth power may all be taken at stage k. -/
theorem iSup_le_sup_map_pow (k : ℕ) : H ≤ U k ⊔ (H).map (T ^ k) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, map_comp]
    apply hg.trans
    refine sup_le ((hu (by omega : 1 ≤ k + 1)).trans le_sup_left) ?_
    apply (map_mono ih).trans
    rw [map_sup]
    exact sup_le_sup (ht _) le_rfl

include ht hp in
/-- A multiple of the kth power in stage n+k comes from stage n. -/
theorem inf_map_pow_eq_map (n k : ℕ) : U (n + k) ⊓ (H).map (T ^ k) = (U n).map (T ^ k) := by
  induction k with
  | zero => rw [add_zero, pow_zero, Module.End.one_eq_id, map_id, map_id,
      inf_eq_left.mpr (le_iSup U n)]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, map_comp, map_comp]
    refine le_antisymm ?_ (le_inf ((map_mono (map_pow_le_add ht n k)).trans (ht _))
      (map_mono (map_mono (le_iSup U n))))
    rintro _ ⟨hy, x, hx, rfl⟩
    exact mem_map_of_mem (ih.le ⟨hp (n + k) ⟨map_iSup_pow_le ht k hx, hy⟩, hx⟩)

end

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {U : ℕ → Submodule R M} {T : Module.End R M}
  (hu : Monotone U) (ht : ∀ n, (U n).map T ≤ U (n + 1))

local notation "H" => (⨆ n, U n)

variable (hg : (⨆ n, U n) ≤ U 1 ⊔ (⨆ n, U n).map T)
  (hp : ∀ n, (⨆ j, U j) ⊓ (U (n + 1)).comap T ≤ U n)

/-- The inclusion of stage n+k computes the quotient by the kth power.
This uses no injectivity assumption on the operator. -/
def truncationEquiv (hu : Monotone U) (ht : ∀ n, (U n).map T ≤ U (n + 1))
    (hg : H ≤ U 1 ⊔ (H).map T) (hp : ∀ n, H ⊓ (U (n + 1)).comap T ≤ U n)
    (n k : ℕ) :
    (U (n + k)).Subquotient ((U n).map (T ^ k)) ≃ₗ[R] (H).Subquotient ((H).map (T ^ k)) := by
  have he : H ≤ (H).map (T ^ k) ⊔ U (n + k) := by
    rw [sup_comm]
    exact (iSup_le_sup_map_pow hu ht hg k).trans (sup_le_sup (hu (Nat.le_add_left k n)) le_rfl)
  exact (subquotientEquivOfEq _ _ _ _
    ((inf_comm _ _).trans (inf_map_pow_eq_map ht hp n k)).symm
    (inf_eq_right.mpr (le_iSup U _)).symm).trans
      (infSubquotientEquivOfLeSup (map_iSup_pow_le ht k) he)

@[simp] theorem truncationEquiv_mk (n k : ℕ) (x : U (n + k)) :
    truncationEquiv hu ht hg hp n k (Quotient.mk x) =
      Quotient.mk (inclusion (le_iSup U (n + k)) x) := by
  rw [truncationEquiv, LinearEquiv.trans_apply, subquotientEquivOfEq_mk,
    infSubquotientEquivOfLeSup_apply_mk]
  rfl

end Submodule
