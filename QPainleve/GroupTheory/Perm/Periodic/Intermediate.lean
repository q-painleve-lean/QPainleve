/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Exchange

/-! # Intermediate orders along periodic exchanges -/

public section

open scoped AddConstMap

namespace AddConstEquiv.PeriodicExchange

variable {m : ℤ} {p q : ℤ ≃+c[m, m] ℤ} {l : List (ℤ ≃+c[m, m] ℤ)} {R : ℤ → ℤ → Prop}

private theorem lt_of_mem_of_getLast (h : (p :: l).IsChain (PeriodicExchange m R))
    (hq : q ∈ p :: l) {x y : ℤ}
    (ht : (p :: l).getLast (by simp) x < (p :: l).getLast (by simp) y)
    (hn : ¬ R x y) : q x < q y := by
  refine h.backwards_induction (fun z ↦ z x < z y) _ ?_ (fun _ ↦ ht) _ hq
  intro u v he hv
  exact lt_of_le_of_ne (le_of_not_gt fun hu ↦ hn (he.rel hu hv))
    ((EquivLike.injective u).ne (ne_of_apply_ne v hv.ne))

/-- On a chain of crossings allowed by an asymmetric relation, every
pair crosses at most once. Permission is therefore determined by the
pairs whose order differs between the two endpoints. -/
theorem chain_iff_of_asymm {S : ℤ → ℤ → Prop} [Std.Asymm S]
    (h : (p :: l).IsChain (PeriodicExchange m S)) :
    (p :: l).IsChain (PeriodicExchange m R) ↔
      ∀ x y, p y < p x → (p :: l).getLast (by simp) x < (p :: l).getLast (by simp) y → R x y := by
  refine ⟨fun he _ _ ↦ rel_of_chain he, fun hr ↦ ?_⟩
  apply h.imp_of_mem_imp
  intro q r hq hr' he
  obtain ⟨hm, a, rfl, ha⟩ := periodicExchange_iff.mp he
  refine periodicExchange_iff.mpr ⟨hm, a, rfl, fun x y hy hx ↦ ?_⟩
  have hn := Std.Asymm.asymm _ _ (ha x y hy hx)
  have hyx : p y < p x :=
    ((EquivLike.injective p).ne (ne_of_apply_ne q (show q y ≠ q x by omega))).lt_or_gt.resolve_right
      fun ht ↦ by have := lt_of_mem h hq ht hn; omega
  apply hr _ _ hyx
  by_contra! hle
  have hn' := (EquivLike.injective ((p :: l).getLast (by simp))).ne
    (ne_of_apply_ne p hyx.ne.symm)
  have ht := lt_of_mem_of_getLast h hr' (lt_of_le_of_ne hle hn'.symm) hn
  rw [trans_apply, trans_apply, hx, periodicSwap_right hm a hy, periodicSwap_left hm a hy] at ht
  omega

/-- With an asymmetric permission relation, an initially ordered pair stays
ordered throughout exactly when it remains ordered at the endpoint. -/
theorem getLast_lt_iff_forall_mem {S : ℤ → ℤ → Prop} [Std.Asymm S]
    (h : (p :: l).IsChain (PeriodicExchange m S))
    {x y : ℤ} (hp : p x < p y) :
    (p :: l).getLast (by simp) x < (p :: l).getLast (by simp) y ↔
      ∀ q ∈ p :: l, q x < q y := by
  refine ⟨fun ht q hq ↦ ?_, fun ha ↦ ha _ (List.getLast_mem (by simp))⟩
  by_cases hxy : S x y
  · exact lt_of_mem h hq hp (Std.Asymm.asymm _ _ hxy)
  · exact lt_of_mem_of_getLast h hq ht hxy

/-- A sorted endpoint reads off all constraints respected throughout
a descent sequence. -/
theorem lt_iff_forall_mem {S : ℤ → ℤ → Prop} [Std.Asymm S]
    (h : (p :: l).IsChain (PeriodicExchange m S))
    (hs : StrictMono ((p :: l).getLast (by simp))) {x y : ℤ} (hp : p x < p y) :
    x < y ↔ ∀ q ∈ p :: l, q x < q y :=
  hs.lt_iff_lt.symm.trans (getLast_lt_iff_forall_mem h hp)

/-- In a sequence resolving descents up to a sorted endpoint, the
permission test amounts to checking every initial inversion. -/
theorem chain_iff (h : (p :: l).IsChain (PeriodicExchange m (· < ·)))
    (hs : StrictMono ((p :: l).getLast (by simp))) :
    (p :: l).IsChain (PeriodicExchange m R) ↔ ∀ x y, x < y → p y < p x → R x y := by
  rw [chain_iff_of_asymm h]
  simp only [hs.lt_iff_lt]
  exact ⟨fun he _ _ hxy hyx ↦ he _ _ hyx hxy, fun he _ _ hyx hxy ↦ he _ _ hxy hyx⟩

end AddConstEquiv.PeriodicExchange
