/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Crossing

/-! # Periodic adjacent exchanges subject to a relation on labels -/

public section

open Function

namespace Equiv.Perm

/-- A numbering sends each label to its position. An exchange swaps an
entire orbit of adjacent positions, and requires `R x y` on every pair
where `x` moves in front of `y`. This relation need not be symmetric
or invariant under period translation. -/
def PeriodicExchange (m : ℤ) (R : ℤ → ℤ → Prop) (p q : Equiv.Perm ℤ) : Prop :=
  ∃ (hm : 1 < m) (a : ℤ), q = p.trans (periodicSwap hm a) ∧
    ∀ x y, p y ≡ a [ZMOD m] → p x = p y + 1 → R x y

variable {m : ℤ} {R R' : ℤ → ℤ → Prop} {p q : Equiv.Perm ℤ}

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

/-- Any pair that changes order over a sequence must have crossed
in at least one of its exchanges. -/
theorem rel_of_chain {l : List (Equiv.Perm ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R)) {x y : ℤ}
    (hp : p y < p x) (hl : (p :: l).getLast (by simp) x < (p :: l).getLast (by simp) y) :
    R x y := by
  induction l generalizing p with
  | nil => exact False.elim (hp.not_ge hl.le)
  | cons q l ih =>
    obtain ⟨ht, hs⟩ := List.isChain_cons_cons.mp h
    rcases (q.injective.ne (ne_of_apply_ne p hp.ne)).lt_or_gt with he | he
    · exact ih hs he hl
    · exact ht.rel hp he

end PeriodicExchange

end Equiv.Perm
