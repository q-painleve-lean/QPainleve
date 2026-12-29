/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic

/-! # Selecting steps of a labelled module -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A : C} [MonObj A] {I J K G H L : Type*}
    (σ : J → H → I × G)

/-- Read selected steps on the original module. The selection can forget
steps or repeat them, and need not respect either indexing factor. -/
@[expose] def select : Labelled I G A ⥤ Labelled J H A where
  obj M := ⟨M.W, fun j h ↦ M.step (σ j h).1 (σ j h).2⟩
  map a := ⟨a.iso, fun j h ↦ a.map_step _ _⟩

@[simp] theorem select_obj_W (M : Labelled I G A) : ((select σ).obj M).W = M.W := by rfl

@[simp] theorem select_obj_step (M : Labelled I G A) (j : J) (h : H) :
    ((select σ).obj M).step j h = M.step (σ j h).1 (σ j h).2 := by rfl

@[simp] theorem select_map_iso {M N : Labelled I G A} (a : M ⟶ N) :
    ((select σ).map a).iso = a.iso := by rfl

instance faithful_select : (select (A := A) σ).Faithful where
  map_injective {M N} _ _ h := hom_ext
    (congrArg (fun a : (select σ).obj M ⟶ (select σ).obj N ↦ a.iso) h)

/-- Successive selections pick the composite family of steps. -/
theorem select_comp (τ : K → L → J × H) :
    select (A := A) σ ⋙ select τ = select fun k l ↦ σ (τ k l).1 (τ k l).2 := by rfl

@[simp] theorem select_id :
    select (A := A) (@Prod.mk I G) = 𝟭 _ := by rfl

/-- If all labels occur, each isomorphism of the selected families already
respects the original family. -/
theorem full_select_of_surjective (hσ : Function.Surjective (Function.uncurry σ)) :
    (select (A := A) σ).Full where
  map_surjective {M N} a := by
    refine ⟨⟨a.iso, fun i g ↦ ?_⟩, hom_ext rfl⟩
    obtain ⟨⟨j, h⟩, he⟩ := hσ (i, g)
    have h₁ := a.map_step j h
    rw [select_obj_step, select_obj_step, show σ j h = (i, g) from he] at h₁
    exact h₁

end CategoryTheory.Mod.Labelled
