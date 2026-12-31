/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.Interval.Set.SuccPred

/-! # Least extensions of partial semilinear maps over an interval -/

public section

open Set Order

namespace LinearPMap

variable {R S M N ι : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S}

/-- Partial semilinear maps on a closed interval admit a least common extension
when each successive overlap is controlled by its predecessor. Its domain
is exactly the join of the domains, and no conditions outside the interval
are needed. -/
theorem exists_isLUB_image_Icc [LinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]
    (p : ι → M →ₛₗ.[σ] N)
    {a b : ι} (hab : a ≤ b)
    (hs : ∀ i ∈ Ico a b, (⨆ k ∈ Icc a i, (p k).domain) ⊓ (p (succ i)).domain ≤ (p i).domain)
    (hf : ∀ i ∈ Ico a b, ∀ (x : (p i).domain) (y : (p (succ i)).domain),
      x.val = y.val → p i x = p (succ i) y) :
    ∃ u, IsLUB (p '' Icc a b) u ∧ u.domain = ⨆ k ∈ Icc a b, (p k).domain := by
  suffices ∀ c, a ≤ c → c ≤ b →
      ∃ u, IsLUB (p '' Icc a c) u ∧ u.domain = ⨆ k ∈ Icc a c, (p k).domain from
    this b hab le_rfl
  intro c hac
  induction hac using Succ.rec with
  | rfl =>
    intro _
    rw [Icc_self, image_singleton, iSup_singleton]
    exact ⟨_, isLUB_singleton, rfl⟩
  | succ j hj ih =>
    intro hsj
    have hjb := (le_succ j).trans hsj
    rcases hjb.eq_or_lt with h | h
    · rw [le_antisymm (hsj.trans h.ge) (le_succ j)]
      exact ih hjb
    obtain ⟨u, hu, hd⟩ := ih hjb
    have le : p j ≤ u := hu.1 (mem_image_of_mem _ (right_mem_Icc.mpr hj))
    have agree (x : u.domain) (y : (p (succ j)).domain) (e : x.val = y.val) :
        u x = p (succ j) y := by
      have hx : x.val ∈ (p j).domain := hs j ⟨hj, h⟩ ⟨hd ▸ x.prop, e.symm ▸ y.prop⟩
      have e' : p j ⟨x.val, hx⟩ = u x := le.2 rfl
      exact e'.symm.trans (hf j ⟨hj, h⟩ _ y e)
    rw [← insert_Icc_right_eq_Icc_succ (hj.trans (le_succ j)), image_insert_eq,
      iSup_insert]
    refine ⟨u.sup _ agree, ⟨?_, ?_⟩, ?_⟩
    · rintro z (rfl | hz)
      · exact u.right_le_sup _ agree
      · exact (hu.1 hz).trans (u.left_le_sup _ agree)
    · exact fun v hv ↦ LinearPMap.sup_le agree (hu.2 (fun z hz ↦ hv (mem_insert_of_mem _ hz)))
        (hv (mem_insert _ _))
    · rw [LinearPMap.domain_sup, hd, sup_comm]

end LinearPMap
