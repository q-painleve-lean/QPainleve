/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Splitting a growing filtration by an injective shift

A complement to the shifted initial step gives the successive coefficients.
The initial step contributes one extra term at the far end of each expansion.
-/

public noncomputable section

open Submodule LinearMap

namespace Module.End

section

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {T : Module.End R M} {U : ℕ → Submodule R M} {P : Submodule R M}

/-- If the preimage of the first step lies in the initial step, disjointness
from the shift of the initial step implies disjointness from the whole image. -/
theorem disjoint_range_of_disjoint_map {A B : Submodule R M} (h : P ≤ B)
    (ht : B.comap T ≤ A) (hd : Disjoint P (A.map T)) : Disjoint P (range T) := by
  rw [disjoint_def] at hd ⊢
  rintro _ hx ⟨y, rfl⟩
  exact hd _ hx ⟨y, ht (h hx), rfl⟩

/-- If the successive steps grow by adjoining the shifted preceding step,
a decomposition of the first step propagates to all later steps. -/
theorem eq_sup_map_of_succ (hm : U 0 ≤ U 1) (h₁ : U 1 = P ⊔ (U 0).map T)
    (hs : ∀ n, U (n + 2) = U (n + 1) ⊔ (U (n + 1)).map T) (n : ℕ) :
    U (n + 1) = P ⊔ (U n).map T := by
  induction n with
  | zero => exact h₁
  | succ n ih =>
    have hu : U n ≤ U (n + 1) := by
      cases n with
      | zero => exact hm
      | succ k => rw [hs k]; exact le_sup_left
    rw [hs n]
    exact le_antisymm (sup_le (ih.le.trans (sup_le_sup_left (map_mono hu) _)) le_sup_right)
      (sup_le ((le_sup_left.trans ih.ge).trans le_sup_left) le_sup_right)

end

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {T : Module.End R M} {U : ℕ → Submodule R M} {P : Submodule R M}

variable (hi : Function.Injective T) (hd : Disjoint P (range T))
  (hu : ∀ n, U (n + 1) = P ⊔ (U n).map T)

/-- Expansion in the shift up to order `n`. The top coefficient belongs
to the initial step and the other coefficients lie in the complement. -/
def shiftExpansion (hi : Function.Injective T) (hd : Disjoint P (range T))
    (hu : ∀ n, U (n + 1) = P ⊔ (U n).map T) :
    (n : ℕ) → ((Fin n → P) × U 0) ≃ₗ[R] U n
  | 0 => LinearEquiv.uniqueProd
  | n + 1 =>
    let e := (shiftExpansion hi hd hu n).trans (equivMapOfInjective T hi (U n))
    let ha : Disjoint P ((U n).map T) :=
      hd.mono_right LinearMap.map_le_range
    ((LinearEquiv.prodCongr (Fin.consLinearEquiv R fun _ : Fin (n + 1) ↦ P).symm
      (LinearEquiv.refl R (U 0))).trans (LinearEquiv.prodAssoc R _ _ _)).trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl R P) e).trans
        ((P.prodEquivSupOfDisjoint _ ha).trans (LinearEquiv.ofEq _ _ (hu n).symm)))

private theorem shiftExpansion_succ (n : ℕ) (x : Fin (n + 1) → P) (y : U 0) :
    (shiftExpansion hi hd hu (n + 1) (x, y) : M) = (x 0 : M) +
      T (shiftExpansion hi hd hu n (fun i ↦ x i.succ, y)) := by
  rw [shiftExpansion]
  simp
  rfl

/-- The order-`n` expansion is the sum of the first `n` shifted coefficients
and the order-`n` shift of the initial vector. -/
@[simp] theorem coe_shiftExpansion (n : ℕ) (x : Fin n → P) (y : U 0) :
    (shiftExpansion hi hd hu n (x, y) : M) =
      (∑ i : Fin n, (T ^ (i : ℕ)) (x i)) + (T ^ n) y := by
  induction n with
  | zero => simp [shiftExpansion]
  | succ n ih =>
    rw [shiftExpansion_succ, ih, map_add, map_sum, Fin.sum_univ_succ]
    simp [pow_succ', add_assoc]

end Module.End
