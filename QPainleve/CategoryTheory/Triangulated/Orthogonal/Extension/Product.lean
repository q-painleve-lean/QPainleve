/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift

/-! # Extensions of a semiorthogonal pair -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {P Q : ObjectProperty C}

/-- An extension in the reverse order of a semiorthogonal pair splits, so it also
admits a presentation in the forward order. -/
theorem extensionProduct_le_swap_of_rightOrthogonal [Q.IsStableUnderShiftBy (1 : ℤ)]
    (ho : Q ≤ P.rightOrthogonal) :
    Q.extensionProduct P ≤ P.extensionProduct Q := by
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  have hh : h = 0 := ho _ (Q.le_shift 1 _ hY) _ hZ
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hh
  exact (P.extensionProduct Q).prop_of_iso ((biprod.braiding Z Y) ≪≫ e.symm)
    ⟨Z, Y, _, _, _, binaryBiproductTriangle_distinguished Z Y, hZ, hY⟩

/-- An object right orthogonal to the first block and a retract of an extension is
a retract of its second term. If the second block is closed under retracts, this
recovers it from the extensions up to summands. -/
theorem retractClosure_extensionProduct_inf_rightOrthogonal [Q.IsStableUnderRetracts]
    [P.ContainsZero] (ho : Q ≤ P.rightOrthogonal) :
    (P.extensionProduct Q).retractClosure ⊓ P.rightOrthogonal = Q := by
  refine le_antisymm ?_ (le_inf ((le_extensionProduct_right P).trans (le_retractClosure _)) ho)
  rintro X ⟨⟨Y, ⟨A, B, f, g, h, ht, hA, hB⟩, ⟨r⟩⟩, hX⟩
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ ht r.r (hX _ hA)
  change r.r = g ≫ k at hk
  exact Q.prop_of_retract (Y := B) ⟨r.i ≫ g, k, by rw [Category.assoc, ← hk, r.retract]⟩ hB

variable [CategoryTheory.IsTriangulated C] [P.IsTriangulated] [Q.IsTriangulated]

/-- The thick envelope of two semiorthogonal triangulated subcategories consists
of summands of their extensions. The octahedral axiom reassociates extensions and
semiorthogonality permits the interchange of the two middle terms. -/
theorem triangEnvelope_sup_eq_retractClosure_extensionProduct (ho : Q ≤ P.rightOrthogonal) :
    (P ⊔ Q).triangEnvelope = (P.extensionProduct Q).retractClosure := by
  have he : (P.extensionProduct Q).extensionProduct (P.extensionProduct Q) ≤
      P.extensionProduct Q := by
    rw [extensionProduct_assoc, ← extensionProduct_assoc Q P Q]
    refine (monotone_extensionProduct_right _
      (monotone_extensionProduct_left _ (extensionProduct_le_swap_of_rightOrthogonal ho))).trans ?_
    rw [extensionProduct_assoc P Q Q, ← extensionProduct_assoc P P]
    have hp : P.extensionProduct P ≤ P.isoClosure :=
      extensionProduct_le_of_isTriangulatedClosed₂' le_rfl le_rfl
    have hq : Q.extensionProduct Q ≤ Q.isoClosure :=
      extensionProduct_le_of_isTriangulatedClosed₂' le_rfl le_rfl
    refine (monotone_extensionProduct_left _ hp).trans
      ((monotone_extensionProduct_right _ hq).trans ?_)
    rw [extensionProduct_isoClosure_left, extensionProduct_isoClosure_right]
  obtain ⟨Z, hZ, hp⟩ := P.exists_prop_of_containsZero
  have hz : (P.extensionProduct Q).retractClosure.ContainsZero :=
    ⟨Z, hZ, le_retractClosure _ _ (le_extensionProduct_left Q _ hp)⟩
  have ht : (P.extensionProduct Q).retractClosure.IsTriangulated := by
    refine
      { toIsStableUnderShift := inferInstance
        toIsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' ?_ }
    intro T hT h₁ h₃
    exact (monotone_retractClosure he) _
      (extensionProduct_retractClosure_retractClosure_le _ _ _
        ⟨_, _, _, _, _, hT, h₁, h₃⟩)
  rw [le_antisymm_iff, triangEnvelope_le_iff, retractClosure_le_iff]
  exact ⟨(sup_le (le_extensionProduct_left Q) (le_extensionProduct_right P)).trans
    (le_retractClosure _), extensionProduct_le_of_isTriangulatedClosed₂
      (le_sup_left.trans (le_triangEnvelope _)) (le_sup_right.trans (le_triangEnvelope _))⟩

end CategoryTheory.ObjectProperty
