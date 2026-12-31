/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-! # A product acting along a finite sequence of sets -/

public section

/-- If each factor acts from one set to its predecessor, their product
acts from the last set to the first. Only the source of the homomorphism
needs to be commutative. The sets need not be nested. -/
theorem MonoidHom.mapsTo_smul_prod {A B M : Type*} [CommMonoid A] [Monoid B] [MulAction B M]
    (φ : A →* B) {n : ℕ} {F : Fin (n + 1) → Set M} {p : Fin n → A}
    (h : ∀ i, Set.MapsTo (φ (p i) • ·) (F i.succ) (F i.castSucc)) :
    Set.MapsTo (φ (∏ i, p i) • ·) (F (Fin.last n)) (F 0) := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, map_mul]
    have h' := ih (F := fun j ↦ F j.castSucc) (p := fun i ↦ p i.castSucc)
      (fun i ↦ by simpa only [Fin.castSucc_succ] using h i.castSucc)
    intro x hx
    simp only [mul_smul]
    exact h' (h (Fin.last n) hx)
