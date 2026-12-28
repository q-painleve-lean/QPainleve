/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Swap
public import Mathlib.Data.List.Chain

/-! # Periodic adjacent exchanges subject to a relation on labels -/

public section

open Function

open scoped AddConstMap

namespace AddConstEquiv

/-- A numbering sends each label to its position. An exchange swaps an
entire orbit of adjacent positions, and requires `R x y` on every pair
where `x` moves in front of `y`. This relation may depend on the
translate. Each numbering, including each member of a chain, commutes
with the period translation by construction. -/
def PeriodicExchange (m : ℤ) (R : ℤ → ℤ → Prop) (p q : ℤ ≃+c[m, m] ℤ) : Prop :=
  ∃ (hm : 1 < m) (a : ℤ), q = p.trans (periodicSwap hm a) ∧
    ∀ x y, p y ≡ a [ZMOD m] → p x = p y + 1 → R x y

variable {m : ℤ} {R R' : ℤ → ℤ → Prop} {p q : ℤ ≃+c[m, m] ℤ}

theorem periodicExchange_iff :
    PeriodicExchange m R p q ↔
      ∃ (hm : 1 < m) (a : ℤ), q = p.trans (periodicSwap hm a) ∧
        ∀ x y, p y ≡ a [ZMOD m] → p x = p y + 1 → R x y := by rfl

namespace PeriodicExchange

/-- A weaker requirement permits the same exchange. -/
theorem mono (h : PeriodicExchange m R p q) (hr : ∀ x y, R x y → R' x y) :
    PeriodicExchange m R' p q := by
  obtain ⟨hm, a, rfl, ha⟩ := h
  exact ⟨hm, a, rfl, fun x y h₁ h₂ ↦ hr _ _ (ha x y h₁ h₂)⟩

/-- Crossing a pair requires permission in the indicated direction. -/
theorem rel (h : PeriodicExchange m R p q) {x y : ℤ} (hp : p y < p x) (hq : q x < q y) :
    R x y := by
  obtain ⟨hm, a, rfl, ha⟩ := h
  obtain ⟨he, ht⟩ := (periodicSwap_inversion_iff hm a hp).mp hq
  exact ha x y he ht

/-- Undoing a simultaneous swap reverses the direction of every crossing. -/
theorem symm (h : PeriodicExchange m R p q) :
    PeriodicExchange m (fun x y ↦ R y x) q p := by
  obtain ⟨hm, a, rfl, ha⟩ := h
  refine ⟨hm, a, ?_, ?_⟩
  · ext i
    simp
  · intro x y he ht
    rw [trans_apply] at he
    rw [trans_apply, trans_apply] at ht
    have hy := periodicSwap_apply_self hm a (p y)
    have hx := periodicSwap_apply_self hm a (p x)
    rw [periodicSwap_left hm a he] at hy
    rw [ht, periodicSwap_right hm a he] at hx
    exact ha y x (hx ▸ he) (by omega)

/-- An initially respected order constraint persists through every
exchange when the reverse crossing is forbidden. -/
theorem lt_of_mem {l : List (ℤ ≃+c[m, m] ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R))
    (hq : q ∈ p :: l) {x y : ℤ} (hp : p x < p y) (hn : ¬ R y x) : q x < q y := by
  refine h.induction (fun r ↦ r x < r y) _ ?_ (fun _ ↦ hp) q hq
  intro u v he hu
  exact lt_of_le_of_ne (le_of_not_gt fun hv ↦ hn (he.rel hu hv))
    ((EquivLike.injective v).ne (ne_of_apply_ne u hu.ne))

/-- A forbidden crossing also propagates an order constraint backwards
from the last numbering to every intermediate one. -/
theorem lt_of_mem_of_getLast {l : List (ℤ ≃+c[m, m] ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R)) (hq : q ∈ p :: l) {x y : ℤ}
    (ht : (p :: l).getLast (by simp) x < (p :: l).getLast (by simp) y)
    (hn : ¬ R x y) : q x < q y := by
  refine h.backwards_induction (fun z ↦ z x < z y) _ ?_ (fun _ ↦ ht) _ hq
  intro u v he hv
  exact lt_of_le_of_ne (le_of_not_gt fun hu ↦ hn (he.rel hu hv))
    ((EquivLike.injective u).ne (ne_of_apply_ne v hv.ne))

/-- Any pair changing order over the sequence must cross at some exchange. -/
theorem rel_of_chain {l : List (ℤ ≃+c[m, m] ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R)) {x y : ℤ}
    (hp : p y < p x) (hl : (p :: l).getLast (by simp) x < (p :: l).getLast (by simp) y) :
    R x y := by
  by_contra hn
  exact hl.not_gt (lt_of_mem h (List.getLast_mem (by simp)) hp hn)

end PeriodicExchange

end AddConstEquiv
