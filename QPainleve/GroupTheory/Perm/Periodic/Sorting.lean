/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Exchange
public import QPainleve.GroupTheory.Perm.Periodic.InversionCount
public import QPainleve.GroupTheory.Perm.Periodic.Descent

/-! # Resolving the inversions of a periodic numbering -/

public section

open Function

namespace Equiv.Perm

variable {m : ℤ} {p : Equiv.Perm ℤ} {R : ℤ → ℤ → Prop}

/-- An inverted adjacent pair and all its translates move in the
increasing direction. It suffices to allow pairs inverted in the given
numbering. -/
theorem periodicExchange_of_descent (hp : Periodic (fun i ↦ p i - i) m)
    (hm : 1 < m) {x y : ℤ} (hlt : x < y) (hxy : p x = p y + 1)
    (hr : ∀ s t, s < t → p t < p s → R s t) :
    PeriodicExchange m (fun s t ↦ s < t ∧ R s t) p (p.trans (periodicSwap hm (p y))) := by
  refine periodicExchange_iff.mpr ⟨hm, _, rfl, fun s t ht hs ↦ ?_⟩
  have he : p t < p s := by omega
  obtain ⟨d, -, hd, hd'⟩ := (periodicSwap_cross_iff hp hm hxy he).mp
    ((periodicSwap_inversion_iff hm (p y) he).mpr ⟨ht, hs⟩)
  have hst : s < t := by omega
  exact ⟨hst, hr s t hst he⟩

/-- If every inverted pair may cross, there is a sorting sequence
consisting solely of resolutions of inversions. It uses exactly one
exchange per inversion orbit. The remaining shift is the choice of
where to start reading the sorted integer line. -/
theorem exists_periodicExchange_chain {p : Equiv.Perm ℤ} (hm : 0 < m)
    (hp : Periodic (fun i ↦ p i - i) m)
    (hr : ∀ x y, x < y → p y < p x → R x y) :
    ∃ l : List (Equiv.Perm ℤ), l.length = (periodicInversions m p).ncard ∧
      (p :: l).IsChain (PeriodicExchange m (fun x y ↦ x < y ∧ R x y)) ∧
      ∃ c : ℤ, ∀ i, (p :: l).getLast (by simp) i = i + c := by
  by_cases hs : StrictMono p
  · have he : periodicInversions m p = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ h ↦
        (hs (mem_periodicInversions.mp h).2.1).not_gt (mem_periodicInversions.mp h).2.2
    exact ⟨[], by simp [he], .singleton _, p 0, eq_add_of_strictMono_int hs⟩
  obtain ⟨x, y, hlt, hxy⟩ := exists_adjacent_descent hs
  have h₁ := one_lt_of_not_strictMono hm hp hs
  let q := p.trans (periodicSwap h₁ (p y))
  have hd : (periodicInversions m q).ncard + 1 = (periodicInversions m p).ncard :=
    ncard_periodicInversions_swap hp h₁ hlt hxy
  have hq : ∀ s t, s < t → q t < q s → R s t := fun s t hst h ↦
    hr s t hst ((periodicSwap_descent_iff hp h₁ hlt hxy hst).mp h).1
  obtain ⟨l, hl, hh, hc⟩ := exists_periodicExchange_chain hm
    (periodic_displacement_swap hp h₁ (p y)) hq
  exact ⟨q :: l, by rw [List.length_cons, hl]; exact hd,
    List.isChain_cons_cons.mpr ⟨periodicExchange_of_descent hp h₁ hlt hxy hr, hh⟩, hc⟩
termination_by (periodicInversions m p).ncard
decreasing_by rw [← hd]; exact Nat.lt_succ_self _

/-- A permitted sorting sequence exists exactly when every inverted
pair may cross. A detour cannot avoid a forbidden crossing. -/
theorem periodicExchange_chain_iff (hm : 0 < m) (hp : Periodic (fun i ↦ p i - i) m) :
    (∃ l : List (Equiv.Perm ℤ), (p :: l).IsChain (PeriodicExchange m R) ∧
      StrictMono ((p :: l).getLast (by simp))) ↔ ∀ x y, x < y → p y < p x → R x y := by
  constructor
  · rintro ⟨l, hl, hs⟩ x y hxy h
    exact PeriodicExchange.rel_of_chain hl h (hs hxy)
  · intro h
    obtain ⟨l, -, hl, c, hc⟩ := exists_periodicExchange_chain hm hp h
    refine ⟨l, hl.imp fun _ _ ht ↦ ht.mono fun _ _ ↦ And.right, fun x y hxy ↦ ?_⟩
    rw [hc, hc]
    exact add_lt_add_left hxy _

end Equiv.Perm
