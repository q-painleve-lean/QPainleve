/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.WeightAction
public import QPainleve.CategoryTheory.GradedObject.Monoidal

/-! # Action of an invertible degree of a graded monoid -/

public section

open CategoryTheory Limits MonoidalCategory GradedObject

namespace CategoryTheory.Functor

open LaxMonoidal

variable {M : Type} [AddMonoid M] {C : Type*} [Category* C] [MonoidalCategory C]
  [∀ (X Y : GradedObject M C), HasTensor X Y]
  [∀ (X Y Z : GradedObject M C), HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject M C), HasGoodTensorTensor₂₃ X Y Z]
  [DecidableEq M] [HasInitial C]
  [∀ A, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj A)]
  [∀ A, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj A)]
  [∀ (X Y Z W : GradedObject M C), HasTensor₄ObjExt X Y Z W]
  [HasCoproducts.{0} C]
  [∀ A : C, PreservesColimitsOfShape (Discrete M) (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape (Discrete M) (tensorRight A)]
  (F : Discrete M ⥤ C) [F.LaxMonoidal]

local notation "deg" => (fun i : M ↦ Discrete.mk i)

variable [IsIso (ε F)]

/-- The product of two complementary weight spaces factors through
the unit by an isomorphism whenever their structure map is invertible. -/
theorem exists_iso_ιTotalMon_mul {i j : M} (h : i + j = 0)
    [IsIso (μ F (deg i) (deg j))] :
    ∃ e : F.obj (deg i) ⊗ F.obj (deg j) ≅ 𝟙_ C,
      (F.ιTotalMon i ⊗ₘ F.ιTotalMon j) ≫ MonObj.mul (X := F.totalMon.X) =
        e.hom ≫ MonObj.one (X := F.totalMon.X) := by
  let e : deg (i + j) ≅ deg 0 := Discrete.eqToIso h
  refine ⟨asIso (μ F (deg i) (deg j)) ≪≫ F.mapIso e ≪≫ (asIso (ε F)).symm, ?_⟩
  rw [ιTotalMon_tensorHom_ιTotalMon_mul, totalMon_one]
  simp [e]

/-- On every module over the total monoid, a homogeneous family acts
invertibly when it admits a complementary degree with invertible
products in both orders. -/
theorem isIso_ιTotalMon_smul (W : Mod C F.totalMon.X) {i j : M} (h : i + j = 0)
    (h' : j + i = 0) [IsIso (μ F (deg i) (deg j))] [IsIso (μ F (deg j) (deg i))] :
    IsIso (F.ιTotalMon i ▷ W.X ≫ ModObj.smul (M := F.totalMon.X) (X := W.X)) := by
  obtain ⟨e, he⟩ := F.exists_iso_ιTotalMon_mul h
  obtain ⟨e', he'⟩ := F.exists_iso_ιTotalMon_mul h'
  exact ModObj.isIso_whiskerRight_smul W.X e e' he he'

end CategoryTheory.Functor
