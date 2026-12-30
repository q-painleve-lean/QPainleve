/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # Propagation along a triangulated endofunctor by cutting down support -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

private theorem prop_iterate_distinguished {T : Triangle C} (hT : T ∈ distTriang C) (n : ℕ) :
    (P (F.obj^[n] T.obj₁) → P (F.obj^[n] T.obj₂) → P (F.obj^[n] T.obj₃)) ∧
    (P (F.obj^[n] T.obj₁) → P (F.obj^[n] T.obj₃) → P (F.obj^[n] T.obj₂)) := by
  induction n generalizing T with
  | zero =>
    exact ⟨P.ext_of_isTriangulatedClosed₃ T hT, P.ext_of_isTriangulatedClosed₂ T hT⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (F.map_distinguished T hT)

variable {α ι : Type*} (σ : C → Set α) (U : ι → Set α)
    (hz : ∀ X, σ X = ∅ → IsZero X)
    (hs : ∀ i (X : C), ∃ (f : X ⟶ F.obj X), ∀ {Z : C}
        (g : F.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk f g δ ∈ distTriang C → σ Z ⊆ σ X \ U i)

include hz hs

/-- Suppose a family of maps from each object to its image under F cuts the
support down by the corresponding loci. For an object covered by n such loci,
the interior n-1 iterates in a triangulated subcategory force membership at
either endpoint to be equivalent to membership at the other. -/
theorem prop_iff_iterate_of_support_subset (s : Finset ι) (K : C)
    (hK : ∀ x ∈ σ K, ∃ i ∈ s, x ∈ U i)
    (h : ∀ j : ℕ, 0 < j → j < s.card → P (F.obj^[j] K)) :
    P K ↔ P (F.obj^[s.card] K) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h ⊢
    obtain ⟨f, hf⟩ := hs i K
    obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
    have hZ (x : α) (hx : x ∈ σ Z) : ∃ j ∈ s, x ∈ U j := by
      obtain ⟨hxK, hxU⟩ := hf g δ hT hx
      obtain ⟨j, hj, hj'⟩ := hK x hxK
      exact ⟨j, (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction), hj'⟩
    rw [Function.iterate_succ_apply]
    by_cases h0 : s.card = 0
    · have hzs : σ Z = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨j, hj, -⟩ := hZ x hx
        simp [Finset.card_eq_zero.mp h0] at hj
      have hp := P.prop_of_isZero (hz Z hzs)
      rw [h0, Function.iterate_zero_apply]
      exact ⟨fun h₁ ↦ P.ext_of_isTriangulatedClosed₂ _ hT h₁ hp,
        fun h₂ ↦ P.ext_of_isTriangulatedClosed₁ _ hT h₂ hp⟩
    have ha : P (F.obj K) := h 1 (by lia) (by lia)
    have hb := h s.card (by lia) (by lia)
    have hc : P K ↔ P Z :=
      ⟨fun h₁ ↦ P.ext_of_isTriangulatedClosed₃ _ hT h₁ ha,
        fun h₃ ↦ P.ext_of_isTriangulatedClosed₁ _ hT ha h₃⟩
    refine hc.trans ((ih Z hZ ?_).trans ?_)
    · intro j hj hj'
      have h' := h (j + 1) (by lia) (by lia)
      rw [Function.iterate_succ_apply] at h'
      exact (prop_iterate_distinguished P F hT j).1 (h j hj (by lia)) h'
    · have hp := prop_iterate_distinguished P F hT s.card
      exact ⟨hp.2 hb, hp.1 hb⟩

end CategoryTheory.ObjectProperty
