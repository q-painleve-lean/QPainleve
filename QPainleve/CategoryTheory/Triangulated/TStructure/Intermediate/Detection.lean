/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate.Criterion
public import QPainleve.CategoryTheory.Triangulated.TStructure.Detection

/-! # Testing an intermediate t-structure through a conservative functor -/

public section

open CategoryTheory Limits Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

/-- For a conservative t-exact functor the images of objects of a bounded
heart determine whether that heart is intermediate. -/
theorem isIntermediate_iff_isGE_isLE_obj_heart (F : C ⥤ D)
    [F.ReflectsIsomorphisms] [F.CommShift ℤ] [F.IsTriangulated]
    (v t : TStructure C) (s : TStructure D) [F.TExact t s]
    (hv : ∀ X, v.bounded X) (n : ℤ) :
    v.IsIntermediate t n ↔
      ∀ Y, v.heart Y → s.IsGE (F.obj Y) (n - 1) ∧ s.IsLE (F.obj Y) n := by
  have hF : JointlyReflectIsomorphisms (fun _ : Unit ↦ F) :=
    ⟨fun f h ↦ by
      have := h ()
      exact isIso_of_reflects_iso f F⟩
  rw [v.isIntermediate_iff_heart_le t hv n]
  change (∀ Y, v.heart Y → t.ge (n - 1) Y ∧ t.le n Y) ↔ _
  simp only [t.ge_iff_isGE, t.le_iff_isLE, hF.isGE_iff t (fun _ ↦ s),
    hF.isLE_iff t (fun _ ↦ s), forall_const]

end CategoryTheory.Functor
