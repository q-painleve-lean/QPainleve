/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # Lifting maps at the last vertex of a string of arrows -/

public section

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] {n : ℕ} {M N : ComposableArrows C n}

/-- A morphism of strings is determined by its last component if postcomposition
along each target arrow is injective on maps from the corresponding source. -/
theorem injective_app_last_of_injective_postcomp
    (h : ∀ i : Fin n, Function.Injective (fun f : M.obj i.castSucc ⟶ N.obj i.castSucc ↦
      f ≫ N.map (homOfLE i.castSucc_le_succ))) :
    Function.Injective (fun f : M ⟶ N ↦ f.app (Fin.last n)) := by
  intro f g he
  ext i
  induction i using Fin.reverseInduction with
  | last => exact he
  | cast i ih =>
    apply h i
    change f.app _ ≫ _ = g.app _ ≫ _
    rw [← f.naturality, ← g.naturality, ih]

/-- A map of last vertices lifts to a morphism of strings whenever each target
arrow admits lifts of maps from the corresponding source. -/
theorem surjective_app_last_of_surjective_postcomp
    (h : ∀ i : Fin n, Function.Surjective (fun f : M.obj i.castSucc ⟶ N.obj i.castSucc ↦
      f ≫ N.map (homOfLE i.castSucc_le_succ))) :
    Function.Surjective (fun f : M ⟶ N ↦ f.app (Fin.last n)) := by
  intro f
  choose lift hl using h
  let app : ∀ j, M.obj j ⟶ N.obj j := Fin.reverseInduction f fun i g ↦
    lift i (M.map (homOfLE i.castSucc_le_succ) ≫ g)
  have he (i : Fin n) : M.map (homOfLE i.castSucc_le_succ) ≫ app i.succ =
      app i.castSucc ≫ N.map (homOfLE i.castSucc_le_succ) := by
    unfold app
    rw [Fin.reverseInduction_castSucc]
    exact (hl i _).symm
  refine ⟨homMk app (fun i hi ↦ he ⟨i, hi⟩), ?_⟩
  exact Fin.reverseInduction_last

end CategoryTheory.ComposableArrows
