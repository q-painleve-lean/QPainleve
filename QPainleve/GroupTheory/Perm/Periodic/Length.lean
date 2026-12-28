/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Sorting

/-! # Minimal length of a periodic sorting sequence -/

public section

open Function

namespace Equiv.Perm.PeriodicExchange

variable {m : ℤ} {p q : Equiv.Perm ℤ} {R : ℤ → ℤ → Prop}

/-- An exchange either removes one inversion orbit or creates one.
In the first case every crossing resolves a descent. -/
theorem ncard_step (h : PeriodicExchange m R p q) (hp : Periodic (fun i ↦ p i - i) m) :
    Periodic (fun i ↦ q i - i) m ∧
      (((periodicInversions m q).ncard + 1 = (periodicInversions m p).ncard ∧
        PeriodicExchange m (· < ·) p q) ∨
      ((periodicInversions m p).ncard + 1 = (periodicInversions m q).ncard ∧
        ¬ PeriodicExchange m (· < ·) p q)) := by
  obtain ⟨hm, a, rfl, -⟩ := periodicExchange_iff.mp h
  let x := p.symm (a + 1)
  let y := p.symm a
  let q := p.trans (periodicSwap hm a)
  have hq := periodic_displacement_swap hp hm a
  have hx : p x = a + 1 := p.apply_symm_apply _
  have hy : p y = a := p.apply_symm_apply _
  have hxy : p x = p y + 1 := by rw [hx, hy]
  refine ⟨hq, ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ y from ne_of_apply_ne p (by omega)) with hlt | hlt
  · have hn := ncard_periodicInversions_swap hp hm hlt hxy
    have he := periodicExchange_of_descent (R := (· < ·)) hp hm hlt hxy fun _ _ h _ ↦ h
    rw [hy] at hn he
    exact .inl ⟨hn, he.mono fun _ _ ↦ And.left⟩
  · have h₁ : q x = a := by
      unfold q
      rw [trans_apply, hx, periodicSwap_right hm a (.refl _)]
    have h₂ : q y = q x + 1 := by
      rw [h₁]
      unfold q
      rw [trans_apply, hy, periodicSwap_left hm a (.refl _)]
    have hi : q.trans (periodicSwap hm (q x)) = p := by
      rw [h₁]
      ext i
      change periodicSwap hm a (periodicSwap hm a (p i)) = p i
      simpa only [periodicSwap_symm] using (periodicSwap hm a).symm_apply_apply (p i)
    have hn := ncard_periodicInversions_swap (p := q) hq hm hlt h₂
    rw [hi] at hn
    exact .inr ⟨hn, fun he ↦ hlt.not_gt (he.rel (show p y < p x by omega)
      (show q x < q y by omega))⟩

/-- The length bounds the decrease in the number of inversion orbits.
Equality characterizes chains which only resolve inversions, even
before sorting is complete. -/
theorem ncard_le_length {l : List (Equiv.Perm ℤ)}
    (h : (p :: l).IsChain (PeriodicExchange m R))
    (hp : Periodic (fun i ↦ p i - i) m) :
    let q := (p :: l).getLast (by simp)
    (periodicInversions m p).ncard ≤ (periodicInversions m q).ncard + l.length ∧
      ((periodicInversions m p).ncard = (periodicInversions m q).ncard + l.length ↔
        (p :: l).IsChain (PeriodicExchange m (· < ·))) := by
  induction l generalizing p with
  | nil => simp
  | cons q l ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hq, hd⟩ := he.ncard_step hp
    obtain ⟨hb, hi⟩ := ih ht hq
    dsimp only [List.getLast_cons_cons, List.length_cons]
    rw [List.isChain_cons_cons, ← hi]
    rcases hd with ⟨hd, hs⟩ | ⟨hd, hs⟩
    · rw [and_iff_right hs]
      omega
    · simp only [hs, false_and, iff_false]
      omega

end Equiv.Perm.PeriodicExchange
