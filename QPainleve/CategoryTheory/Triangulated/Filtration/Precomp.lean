/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Factors

/-! # Prepending a distinguished triangle to a filtration -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ} {M : ComposableArrows C n}

namespace DistinguishedFactors

variable (T : M.DistinguishedFactors)
    {A B : C} {u : A ⟶ M.left} {v : M.left ⟶ B} {w : B ⟶ A⟦(1 : ℤ)⟧}
    (ht : Triangle.mk u v w ∈ distTriang C)

/-- Prepend a triangle, taking its third term as the new initial factor. -/
@[expose] def precomp (ht : Triangle.mk u v w ∈ distTriang C) :
    (M.precomp u).DistinguishedFactors where
  obj := Fin.cases B T.obj
  π := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact v
    | succ i => exact T.π i
  δ := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact w
    | succ i => exact T.δ i
  distinguished := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => exact T.distinguished i

@[simp] lemma precomp_obj_zero : (T.precomp ht).obj 0 = B := by rfl

@[simp] lemma precomp_obj_succ (i : Fin n) : (T.precomp ht).obj i.succ = T.obj i := by rfl

@[simp] lemma precomp_π_zero : (T.precomp ht).π 0 = v := by rfl

@[simp] lemma precomp_π_succ (i : Fin n) : (T.precomp ht).π i.succ = T.π i := by rfl

@[simp] lemma precomp_δ_zero : (T.precomp ht).δ 0 = w := by rfl

@[simp] lemma precomp_δ_succ (i : Fin n) : (T.precomp ht).δ i.succ = T.δ i := by rfl

end DistinguishedFactors

end CategoryTheory.ComposableArrows
