/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Generation.Support

/-! # Generation by consecutive terms of an orbit -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

section

variable {C : Type*} [Category* C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ C)

variable (K : ℤ → C) (e : ∀ m : ℤ, F.obj (K m) ≅ K (m + 1))

include e in
private theorem prop_iterate_iff_prop_add (m : ℤ) (i : ℕ) :
    P (F.obj^[i] (K m)) ↔ P (K (m + i)) := by
  suffices Nonempty (F.obj^[i] (K m) ≅ K (m + i)) from P.prop_iff_of_iso this.some
  induction i with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨Iso.refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', show m + ↑(i + 1) = m + i + 1 by lia]
    exact ⟨F.mapIso ih.some ≪≫ e _⟩

end

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

variable (K : ℤ → C) (e : ∀ m : ℤ, F.obj (K m) ≅ K (m + 1))

variable {α ι : Type*} (σ : C → Set α) (U : ι → Set α)
    (hz : ∀ X, σ X = ∅ → IsZero X)
    (hs : ∀ i (X : C), ∃ (f : X ⟶ F.obj X), ∀ {Z : C}
        (g : F.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g δ ∈ distTriang C → σ Z ⊆ σ X \ U i)

include hz hs

include e in
/-- If n loci cover the supports along a two-sided orbit of F, any n consecutive
terms generate all terms by shifts and triangles. The support assignment need
only detect zero and control cones of the chosen maps. -/
theorem prop_of_consecutive_of_support_subset (s : Finset ι)
    (hK : ∀ m, ∀ x ∈ σ (K m), ∃ i ∈ s, x ∈ U i)
    (a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + s.card → P (K m)) (b : ℤ) :
    P (K b) := by
  by_cases hn : s.card = 0
  · apply P.prop_of_isZero
    apply hz
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨i, hi, -⟩ := hK b x hx
    simp [Finset.card_eq_zero.mp hn] at hi
  have step (m : ℤ) (hm : ∀ j : ℤ, m < j → j < m + s.card → P (K j)) :
      P (K m) ↔ P (K (m + s.card)) := by
    refine (prop_iff_iterate_of_support_subset P F σ U hz hs s (K m) (hK m) ?_).trans
      (prop_iterate_iff_prop_add P F K e m s.card)
    intro i hi hi'
    exact (prop_iterate_iff_prop_add P F K e m i).mpr (hm _ (by lia) (by lia))
  suffices ∀ m : ℤ, b ≤ m → m < b + s.card → P (K m) from this b le_rfl (by lia)
  induction b using Int.inductionOn' (b := a) with
  | zero => exact h
  | succ m _ ih =>
    intro j hj hj'
    by_cases hjm : j < m + s.card
    · exact ih _ (by lia) hjm
    rw [show j = m + s.card by lia]
    exact (step m fun n hn hn' ↦ ih n hn.le hn').mp (ih m le_rfl (by lia))
  | pred m _ ih =>
    intro j hj hj'
    by_cases hjm : m ≤ j
    · exact ih _ hjm (by lia)
    rw [show j = m - 1 by lia]
    exact (step (m - 1) fun n hn hn' ↦ ih n (by lia) (by lia)).mpr (ih _ (by lia) (by lia))

end CategoryTheory.ObjectProperty
