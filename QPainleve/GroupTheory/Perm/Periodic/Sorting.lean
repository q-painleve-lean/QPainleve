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

open scoped AddConstMap

namespace AddConstEquiv

variable {m : ℤ} {p : ℤ ≃+c[m, m] ℤ} {R : ℤ → ℤ → Prop}

/-- The permission needed for a single adjacent exchange is confined
to the translates of the exchanged pair. -/
theorem periodicExchange_of_adjacent (hm : 1 < m) {x y : ℤ} (hxy : p x = p y + 1)
    (hr : ∀ d, m ∣ d → R (x + d) (y + d)) :
    PeriodicExchange m R p (p.trans (periodicSwap hm (p y))) := by
  refine periodicExchange_iff.mpr ⟨hm, _, rfl, fun s t ht hs ↦ ?_⟩
  have he : p t < p s := by omega
  obtain ⟨d, hd, rfl, rfl⟩ := (periodicSwap_cross_iff p hm hxy he).mp
    ((periodicSwap_inversion_iff hm (p y) he).mpr ⟨ht, hs⟩)
  exact hr d hd

/-- If every inverted pair may cross, there is a sorting sequence
consisting solely of resolutions of inversions. It uses exactly one
exchange per inversion orbit. The remaining shift is the choice of
where to start reading the sorted integer line. -/
theorem exists_periodicExchange_chain (hm : 0 < m) (p : ℤ ≃+c[m, m] ℤ)
    (hr : ∀ x y, x < y → p y < p x → R x y) :
    ∃ l : List (ℤ ≃+c[m, m] ℤ), l.length = (periodicInversions m p).ncard ∧
      (p :: l).IsChain (PeriodicExchange m (fun x y ↦ x < y ∧ R x y)) ∧
      ∃ c : ℤ, ∀ i, (p :: l).getLast (by simp) i = i + c := by
  by_cases hs : StrictMono p
  · exact ⟨[], by simp [periodicInversions_eq_empty_of_monotone hs.monotone],
      .singleton _, p 0, Equiv.Perm.eq_add_of_strictMono_int (p := p.toEquiv) hs⟩
  obtain ⟨x, y, hlt, hxy⟩ := Equiv.Perm.exists_adjacent_descent (p := p.toEquiv) hs
  change p x = p y + 1 at hxy
  have h₁ := one_lt_of_not_strictMono hm hs
  let q := p.trans (periodicSwap h₁ (p y))
  have hd : (periodicInversions m q).ncard + 1 = (periodicInversions m p).ncard :=
    ncard_periodicInversions_swap p h₁ hlt hxy
  have hq : ∀ s t, s < t → q t < q s → R s t := fun s t hst h ↦
    hr s t hst ((periodicSwap_descent_iff p h₁ hlt hxy hst).mp h).1
  obtain ⟨l, hl, hh, hc⟩ := exists_periodicExchange_chain hm q hq
  refine ⟨q :: l, by rw [List.length_cons, hl]; exact hd,
    List.isChain_cons_cons.mpr ⟨periodicExchange_of_adjacent h₁ hxy ?_, hh⟩, hc⟩
  intro d hd
  refine ⟨by omega, hr _ _ (by omega) ?_⟩
  rw [AddConstMapClass.map_add_of_dvd p _ hd, AddConstMapClass.map_add_of_dvd p _ hd]
  omega
termination_by (periodicInversions m p).ncard
decreasing_by rw [← hd]; exact Nat.lt_succ_self _

/-- A permitted sorting sequence exists exactly when every inverted
pair may cross. A detour cannot avoid a forbidden crossing. -/
theorem periodicExchange_chain_iff (hm : 0 < m) (p : ℤ ≃+c[m, m] ℤ) :
    (∃ l : List (ℤ ≃+c[m, m] ℤ), (p :: l).IsChain (PeriodicExchange m R) ∧
      StrictMono ((p :: l).getLast (by simp))) ↔ ∀ x y, x < y → p y < p x → R x y := by
  constructor
  · rintro ⟨l, hl, hs⟩ x y hxy h
    exact PeriodicExchange.rel_of_chain hl h (hs hxy)
  · intro h
    obtain ⟨l, -, hl, c, hc⟩ := exists_periodicExchange_chain hm p h
    refine ⟨l, hl.imp fun _ _ ht ↦ ht.mono fun _ _ ↦ And.right, fun x y hxy ↦ ?_⟩
    rw [hc, hc]
    exact add_lt_add_left hxy _

end AddConstEquiv
