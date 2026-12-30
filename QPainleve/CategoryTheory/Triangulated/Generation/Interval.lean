/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator

/-! # Sharp length for consecutive generators -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- A nonempty interval generates the whole orbit if membership in a triangulated
subcategory propagates from its terms. -/
theorem triangEnvelope_ofObj_Ico_eq [IsTriangulated C] (K : ℤ → C) {a b : ℤ} (hab : a < b)
    (h : ∀ (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
      (∀ m : ℤ, a ≤ m → m < b → P (K m)) → ∀ m : ℤ, P (K m)) :
    (ofObj (fun i : Set.Ico a b ↦ K i.val)).triangEnvelope = (ofObj K).triangEnvelope := by
  let L : Set.Ico a b → C := fun i ↦ K i.val
  have : Nonempty (Set.Ico a b) := ⟨⟨a, le_rfl, hab⟩⟩
  apply le_antisymm
  · apply monotone_triangEnvelope
    rw [ofObj_le_iff]
    exact fun i ↦ ofObj_apply K i.val
  · rw [triangEnvelope_le_iff, ofObj_le_iff]
    exact h (ofObj L).triangEnvelope
      (fun m hm hm' ↦ (ofObj L).le_triangEnvelope _ (ofObj_apply L ⟨m, hm, hm'⟩))

/-- If the first n terms from a suffice, sharpness on a given interval only needs
a nonzero right endpoint orthogonal to that interval when it is too short. -/
theorem triangEnvelope_ofObj_Ico_eq_iff [IsTriangulated C] (K : ℤ → C)
    (a b : ℤ) (n : ℕ) (hn : 0 < n)
    (hprop : ∀ (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
      (∀ m : ℤ, a ≤ m → m < a + n → P (K m)) → ∀ m : ℤ, P (K m))
    (hne : b < a + n → ¬ IsZero (K b))
    (horth : b < a + n → ∀ i : Set.Ico a b, ∀ j : ℤ, Subsingleton (K b ⟶ (K i.val)⟦j⟧)) :
    (ofObj (fun i : Set.Ico a b ↦ K i.val)).triangEnvelope = (ofObj K).triangEnvelope ↔
      a + n ≤ b := by
  constructor
  · intro h
    by_contra! hlt
    have hm := (ofObj K).le_triangEnvelope _ (ofObj_apply K b)
    rw [← h] at hm
    refine not_triangEnvelope_of_subsingleton_hom _ (hne hlt) ?_ hm
    rintro _ ⟨i⟩
    exact horth hlt i
  · intro h
    apply triangEnvelope_ofObj_Ico_eq K (by lia)
    intro P _ _ hP
    exact hprop P fun m hm hm' ↦ hP m hm (lt_of_lt_of_le hm' h)

end CategoryTheory.ObjectProperty
