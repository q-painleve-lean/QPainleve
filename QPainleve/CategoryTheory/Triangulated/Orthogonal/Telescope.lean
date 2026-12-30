/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.Preadditive.Telescope
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-! # Double orthogonality from a sequence of morphisms with prescribed cones -/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Preadditive C]

private theorem map_telescopeMap_eq_id {A : Type*} [Category* A] [Preadditive A]
    (H : C ⥤ A) [H.Additive] (D : ℕ ⥤ C) [HasCoproduct D.obj]
    [PreservesColimit (Discrete.functor D.obj) H]
    (hz : ∀ i : ℕ, H.map (D.map (homOfLE (i.le_add_right 1))) = 0) :
    H.map D.telescopeMap = 𝟙 _ := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit H D.obj)
  intro i
  change H.map (Sigma.ι D.obj i) ≫ _ = H.map (Sigma.ι D.obj i) ≫ _
  rw [← H.map_comp, Functor.ι_telescopeMap, H.map_sub, H.map_comp, hz, zero_comp,
    sub_zero, Category.comp_id]

private theorem eq_zero_of_isIso_telescopeMap (D : ℕ ⥤ C) [HasCoproduct D.obj]
    [IsIso D.telescopeMap] {Z : C} (u : ∀ i, D.obj i ⟶ Z)
    (hu : ∀ i : ℕ, D.map (homOfLE (i.le_add_right 1)) ≫ u (i + 1) = u i) :
    u 0 = 0 := by
  have h : Sigma.desc u = 0 := by
    rw [← cancel_epi D.telescopeMap, comp_zero]
    apply Sigma.hom_ext
    intro i
    simp [Preadditive.sub_comp, hu]
  rw [← Sigma.ι_comp_desc u 0, h, comp_zero]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]
    [Pretriangulated C]

/-- If the cones of the transitions belong to a shift-stable class `P` and a jointly
conservative family of additive functors preserving the coproduct of the stages kills
every transition, the initial stage is left orthogonal to the right orthogonal of `P`. -/
theorem ObjectProperty.leftOrthogonal_rightOrthogonal_of_map_eq_zero
    (P : ObjectProperty C) [P.IsStableUnderShift ℤ] {J : Type*} {A : J → Type*}
    [∀ j, Category (A j)] [∀ j, Preadditive (A j)] {H : ∀ j, C ⥤ A j}
    [∀ j, (H j).Additive] (hH : JointlyReflectIsomorphisms H)
    {Y : ℕ → C} [HasCoproduct Y] [∀ j, PreservesColimit (Discrete.functor Y) (H j)]
    (f : ∀ i, Y i ⟶ Y (i + 1)) (hf : ∀ i, P.trW (f i))
    (hz : ∀ j i, (H j).map (f i) = 0) :
    P.rightOrthogonal.leftOrthogonal (Y 0) := by
  intro Z g hZ
  have hl (i : ℕ) : P.rightOrthogonal.isLocal (f i) :=
    P.rightOrthogonal.trW_leftOrthogonal_le_isLocal _
      (trW_monotone P.le_leftOrthogonal_rightOrthogonal _ (hf i))
  let e (i : ℕ) := (hl i).homEquiv Z hZ
  let u : ∀ i, Y i ⟶ Z := Nat.rec g fun i v ↦ (e i).symm v
  have hu (i : ℕ) : f i ≫ u (i + 1) = u i := (e i).apply_symm_apply _
  let D := Functor.ofSequence f
  have : HasCoproduct D.obj := inferInstanceAs (HasCoproduct Y)
  have (j : J) : PreservesColimit (Discrete.functor D.obj) (H j) :=
    inferInstanceAs (PreservesColimit (Discrete.functor Y) (H j))
  have hi (j : J) : IsIso ((H j).map D.telescopeMap) := by
    rw [map_telescopeMap_eq_id (H j) D (by intro i; simpa [D] using hz j i)]
    infer_instance
  have := hH.isIso D.telescopeMap
  refine eq_zero_of_isIso_telescopeMap D u ?_
  intro i
  simpa [D] using hu i

end CategoryTheory
