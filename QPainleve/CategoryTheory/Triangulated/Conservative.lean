/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-! # Detecting isomorphisms by detecting zero objects in triangulated categories -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace CategoryTheory

variable {C I : Type*} {D : I → Type*} [Category* C] [∀ i, Category* (D i)]
  [Preadditive C] [∀ i, Preadditive (D i)] [HasZeroObject C] [∀ i, HasZeroObject (D i)]
  [HasShift C ℤ] [∀ i, HasShift (D i) ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive]
  [Pretriangulated C] [∀ i, Pretriangulated (D i)]
  (F : ∀ i, C ⥤ D i) [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]

/-- Joint conservativity of triangulated functors is equivalent to joint
detection of zero objects, by testing a cone of each morphism. -/
theorem jointlyReflectIsomorphisms_iff_forall_isZero_obj :
    JointlyReflectIsomorphisms F ↔ ∀ X, (∀ i, IsZero ((F i).obj X)) → IsZero X := by
  refine ⟨fun h _ ↦ h.isZero_iff.mpr, fun h ↦ ⟨?_⟩⟩
  intro X Y f hf
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).mp
  exact h Z fun i ↦
    (Triangle.isZero₃_iff_isIso₁ _ ((F i).map_distinguished _ hT)).mpr (hf i)

end CategoryTheory
