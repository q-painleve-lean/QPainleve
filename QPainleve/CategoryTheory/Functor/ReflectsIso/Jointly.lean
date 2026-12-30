/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-! # Joint conservativity of evaluations and composites -/

public section

namespace CategoryTheory

/-- Repeating a conservative functor over a nonempty index set gives
a jointly conservative family. -/
theorem Functor.jointlyReflectIsomorphisms_const {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.ReflectsIsomorphisms] (I : Type*) [Nonempty I] :
    JointlyReflectIsomorphisms (fun _ : I ↦ F) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨fun f h ↦ by
    have := h i
    exact isIso_of_reflects_iso f F⟩

/-- Precomposing with a conservative functor preserves joint conservativity. -/
theorem JointlyReflectIsomorphisms.precomp {C B I : Type*} {D : I → Type*}
    [Category* C] [Category* B]
    [∀ i, Category* (D i)] {F : ∀ i, C ⥤ D i} (hF : JointlyReflectIsomorphisms F)
    (G : B ⥤ C) [G.ReflectsIsomorphisms] :
    JointlyReflectIsomorphisms (fun i ↦ G ⋙ F i) where
  isIso f h := by
    have := (hF.isIso_iff (G.map f)).mpr h
    exact isIso_of_reflects_iso f G

/-- A natural transformation is invertible when it is invertible at every
object of the indexing category. -/
theorem jointlyReflectIsomorphisms_evaluation (J A : Type*) [Category* J] [Category* A] :
    JointlyReflectIsomorphisms (fun j ↦ (evaluation J A).obj j) where
  isIso f h := (NatTrans.isIso_iff_isIso_app f).mpr h

end CategoryTheory
