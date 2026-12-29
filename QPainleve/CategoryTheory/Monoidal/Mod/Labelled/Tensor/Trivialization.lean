/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.MapTensor
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image

/-! # A trivialization of the tensor factor after transport -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C} [MonObj A]
    {L : C} (e : F.obj L ≅ 𝟙_ D)

variable [Limits.HasImages C] [Limits.HasImages D] [F.PreservesImageSubobjects]

/-- On the labelled groupoids a trivialized twist becomes isomorphic
to the untwisted module, including the prescribed steps. -/
def mapLabelledUntwist {I G : Type*} (M : Mod.Labelled I G A) :
    F.mapLabelled.obj ((Mod.Labelled.tensorBy L).obj M) ≅ F.mapLabelled.obj M :=
  (Groupoid.isoEquivHom _ _).symm ⟨F.mapModUntwist e M.W,
    fun i k ↦ F.mapModUntwist_step e M.W (M.step i k)⟩

@[simp] theorem mapLabelledUntwist_hom_iso {I G : Type*} (M : Mod.Labelled I G A) :
    (F.mapLabelledUntwist e M).hom.iso = F.mapModUntwist e M.W := by rfl

@[simp] theorem mapLabelledUntwist_inv_iso {I G : Type*} (M : Mod.Labelled I G A) :
    (F.mapLabelledUntwist e M).inv.iso = (F.mapModUntwist e M.W).symm := by rfl

end CategoryTheory.Functor
