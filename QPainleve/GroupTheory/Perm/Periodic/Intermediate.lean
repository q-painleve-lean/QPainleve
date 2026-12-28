/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Exchange

/-! # Intermediate orders along periodic exchanges -/

public section

namespace Equiv.Perm.PeriodicExchange

variable {m : ℤ} {p q : Equiv.Perm ℤ} {l : List (Equiv.Perm ℤ)} {R : ℤ → ℤ → Prop}

/-- An order constraint which is respected initially and whose reversal
is forbidden is respected at every intermediate numbering. -/
theorem lt_of_mem (h : (p :: l).IsChain (PeriodicExchange m R))
    (hq : q ∈ p :: l) {x y : ℤ} (hp : p x < p y) (hn : ¬ R y x) : q x < q y := by
  induction l generalizing p with
  | nil => simpa [List.mem_singleton.mp hq] using hp
  | cons r l ih =>
    rcases List.mem_cons.mp hq with rfl | ht
    · exact hp
    obtain ⟨he, hu⟩ := List.isChain_cons_cons.mp h
    exact ih hu ht (lt_of_le_of_ne (le_of_not_gt fun h ↦ hn (he.rel hp h))
      (r.injective.ne (ne_of_apply_ne p hp.ne)))

/-- Along a chain resolving descents, it suffices to test the exchange
relation on pairs inverted at the start. The test is exact if the
final numbering is increasing. -/
theorem chain_iff (h : (p :: l).IsChain (PeriodicExchange m (· < ·)))
    (hs : StrictMono ((p :: l).getLast (by simp))) :
    (p :: l).IsChain (PeriodicExchange m R) ↔ ∀ x y, x < y → p y < p x → R x y := by
  refine ⟨fun he x y hxy h' ↦ rel_of_chain he h' (hs hxy), fun hr ↦ ?_⟩
  apply h.imp_of_mem_imp
  intro q r hq _ he
  obtain ⟨hm, a, rfl, ha⟩ := periodicExchange_iff.mp he
  refine periodicExchange_iff.mpr ⟨hm, a, rfl, fun x y hy hx ↦ ?_⟩
  have hxy := ha x y hy hx
  refine hr x y hxy ((p.injective.ne hxy.ne.symm).lt_or_gt.resolve_right fun h' ↦ ?_)
  have ht := lt_of_mem h hq h' hxy.not_gt
  omega

end Equiv.Perm.PeriodicExchange
