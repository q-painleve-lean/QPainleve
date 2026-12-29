/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.Comp

/-! # Naturality of finite strings of linear maps -/

public section

namespace LinearMap

variable {R : Type*} [Semiring R] {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
    (f : ∀ i : Fin n, X i.succ →ₗ[R] X i.castSucc)

/-- A family of maps compatible with all the arrows of a string is compatible
with their composite. -/
theorem comp_compFin_eq {Z : Type*} [AddCommMonoid Z] [Module R Z]
    (p : ∀ i, X i →ₗ[R] Z) (h : ∀ j : Fin n, p j.castSucc ∘ₗ f j = p j.succ) :
    p 0 ∘ₗ compFin X f = p (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    erw [compFin_succ, ← comp_assoc, h 0]
    exact ih (X := fun i ↦ X i.succ) (fun j ↦ f j.succ) (fun i ↦ p i.succ) (fun j ↦ h j.succ)

/-- A morphism of strings intertwines the full composites. -/
theorem compFin_naturality {Y : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (Y i)] [∀ i, Module R (Y i)]
    (g : ∀ i : Fin n, Y i.succ →ₗ[R] Y i.castSucc)
    (p : ∀ i, X i →ₗ[R] Y i)
    (h : ∀ j : Fin n, p j.castSucc ∘ₗ f j = g j ∘ₗ p j.succ) :
    p 0 ∘ₗ compFin X f = compFin Y g ∘ₗ p (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    erw [compFin_succ, compFin_succ, ← comp_assoc, h 0, comp_assoc, comp_assoc]
    exact congrArg (fun q ↦ g 0 ∘ₗ q) (ih (X := fun i ↦ X i.succ) (fun j ↦ f j.succ)
      (Y := fun i ↦ Y i.succ) (fun j ↦ g j.succ) (fun j ↦ p j.succ) (fun j ↦ h j.succ))

end LinearMap
