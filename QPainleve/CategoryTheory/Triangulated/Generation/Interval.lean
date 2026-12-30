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

/-- Test the left orthogonal of a thick envelope on its original generators. -/
theorem leftOrthogonal_triangEnvelope_iff (P : ObjectProperty C) (X : C) :
    P.triangEnvelope.leftOrthogonal X ↔
      ∀ Y, P Y → ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧) := by
  rw [leftOrthogonal_triangEnvelope]
  constructor
  · intro h Y hY n
    exact ⟨fun f g ↦ (h f ⟨Y, n, Iso.refl _, hY⟩).trans (h g ⟨Y, n, Iso.refl _, hY⟩).symm⟩
  · rintro h Z f ⟨Y, n, e, hY⟩
    rw [← cancel_mono e.hom, zero_comp]
    exact (h Y hY n).elim _ _

/-- A nonzero object orthogonal to all shifts of the generators cannot belong
to their thick closure. -/
theorem not_mem_triangEnvelope_of_subsingleton (P : ObjectProperty C) {X : C}
    (hx : ¬ IsZero X) (h : ∀ Y, P Y → ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧)) :
    ¬ P.triangEnvelope X := by
  intro hX
  exact hx ((IsZero.iff_id_eq_zero _).mpr ((P.leftOrthogonal_triangEnvelope_iff X).mpr h (𝟙 X) hX))

/-- If n consecutive terms suffice and each term is left orthogonal to its n-1
immediate predecessors, the bound is sharp on every interval. -/
theorem triangEnvelope_ofObj_Ico_eq_iff [IsTriangulated C] (K : ℤ → C)
    (n : ℕ) (hn : 0 < n)
    (hprop : ∀ (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms],
      ∀ a : ℤ, (∀ m : ℤ, a ≤ m → m < a + n → P (K m)) → ∀ m : ℤ, P (K m))
    (hne : ∀ b, ¬ IsZero (K b))
    (horth : ∀ a b : ℤ, a < b → b < a + n → ∀ j : ℤ, Subsingleton (K b ⟶ (K a)⟦j⟧))
    (a b : ℤ) :
    (ofObj (fun i : Set.Ico a b ↦ K i.val)).triangEnvelope = (ofObj K).triangEnvelope ↔
      a + n ≤ b := by
  constructor
  · intro h
    by_contra! hlt
    have hm := (ofObj K).le_triangEnvelope _ (ofObj_apply K b)
    rw [← h] at hm
    refine not_mem_triangEnvelope_of_subsingleton _ (hne b) ?_ hm
    rintro _ ⟨i⟩
    exact horth i.val b i.property.2 (hlt.trans_le (add_le_add_left i.property.1 _))
  · intro h
    apply triangEnvelope_ofObj_Ico_eq K (by lia)
    intro P _ _ hP
    exact hprop P a fun m hm hm' ↦ hP m hm (lt_of_lt_of_le hm' h)

end CategoryTheory.ObjectProperty
