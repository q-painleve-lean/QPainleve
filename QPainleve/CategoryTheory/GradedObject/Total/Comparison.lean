/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.GradedObject.Monoidal

/-!
# Comparing total monoids under a monoidal functor

A functor preserving the relevant coproduct transports the unit and product
of the total monoid to those computed on the image of each summand.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory GradedObject Multiplicative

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
  {D : Type*} [Category* D] [MonoidalCategory D]
  [∀ (X Y : GradedObject M D), HasTensor X Y]
  [∀ (X Y Z : GradedObject M D), HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject M D), HasGoodTensorTensor₂₃ X Y Z]
  [HasInitial D]
  [∀ A, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj A)]
  [∀ A, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj A)]
  [∀ (X Y Z W : GradedObject M D), HasTensor₄ObjExt X Y Z W]
  [HasCoproducts.{0} D]
  [∀ A : D, PreservesColimitsOfShape (Discrete M) (tensorLeft A)]
  [∀ A : D, PreservesColimitsOfShape (Discrete M) (tensorRight A)]
variable (F : Discrete (Multiplicative M) ⥤ C) [F.LaxMonoidal]
    (G : C ⥤ D) [G.LaxMonoidal]
    [PreservesColimit (Discrete.functor (fun i : M ↦ F.obj (Discrete.mk (ofAdd i)))) G]

/-- Passing to the total algebra commutes with any lax monoidal functor
preserving the coproduct of these homogeneous objects. -/
def totalMonCompIso : (F ⋙ G).totalMon ≅ G.mapMon.obj F.totalMon := by
  let X (i : M) := F.obj (Discrete.mk (ofAdd i))
  refine Mon.mkIso (PreservesCoproduct.iso G X).symm ?_ ?_
  · change MonObj.one (X := (F ⋙ G).totalMon.X) ≫ (PreservesCoproduct.iso G X).inv =
      ε G ≫ G.map (MonObj.one (X := F.totalMon.X))
    erw [PreservesCoproduct.iso_inv, totalMon_one, totalMon_one, comp_ε,
      Category.assoc, Category.assoc]
    erw [ι_comp_sigmaComparison G X, G.map_comp]
    rfl
  · change MonObj.mul (X := (F ⋙ G).totalMon.X) ≫ (PreservesCoproduct.iso G X).inv =
      ((PreservesCoproduct.iso G X).inv ⊗ₘ (PreservesCoproduct.iso G X).inv) ≫
        μ G _ _ ≫ G.map (MonObj.mul (X := F.totalMon.X))
    rw [PreservesCoproduct.iso_inv]
    let Y (i : M) := G.obj (X i)
    refine total_tensor_hom_ext (X := Y) (Y := Y) fun i j ↦ ?_
    erw [← Category.assoc, (F ⋙ G).ιTotalMon_tensorHom_ιTotalMon_mul i j,
      Category.assoc, ι_comp_sigmaComparison G X, comp_μ, tensorHom_comp_tensorHom_assoc,
      ι_comp_sigmaComparison G X, ι_comp_sigmaComparison G X, μ_natural_assoc, ← G.map_comp,
      F.ιTotalMon_tensorHom_ιTotalMon_mul i j, G.map_comp, Category.assoc]
    rfl

@[reassoc (attr := simp)] theorem ιTotalMon_totalMonCompIso_hom (i : M) :
    (F ⋙ G).ιTotalMon i ≫ (F.totalMonCompIso G).hom.hom = G.map (F.ιTotalMon i) :=
  ι_comp_sigmaComparison G (fun j ↦ F.obj (Discrete.mk (ofAdd j))) i

@[reassoc, simp] theorem map_ιTotalMon_totalMonCompIso_inv (i : M) :
    G.map (F.ιTotalMon i) ≫ (F.totalMonCompIso G).inv.hom = (F ⋙ G).ιTotalMon i := by
  let e := (Mon.forget D).mapIso (F.totalMonCompIso G)
  change G.map (F.ιTotalMon i) ≫ e.inv = _
  erw [Iso.comp_inv_eq]
  exact (F.ιTotalMon_totalMonCompIso_hom G i).symm

/-- The comparison is natural in monoidal maps of the family of summands. -/
@[reassoc] theorem totalMonCompIso_naturality
    {F' : Discrete (Multiplicative M) ⥤ C} [F'.LaxMonoidal]
    [PreservesColimit (Discrete.functor (fun i : M ↦ F'.obj (Discrete.mk (ofAdd i)))) G]
    (τ : F ⟶ F') [NatTrans.IsMonoidal τ] :
    totalMonMap (whiskerRight τ G) ≫ (F'.totalMonCompIso G).hom =
      (F.totalMonCompIso G).hom ≫ G.mapMon.map (totalMonMap τ) := by
  ext1
  apply (F ⋙ G).totalMon_hom_ext
  intro i
  change (F ⋙ G).ιTotalMon i ≫ (totalMonMap (whiskerRight τ G)).hom ≫
    (F'.totalMonCompIso G).hom.hom =
    (F ⋙ G).ιTotalMon i ≫ (F.totalMonCompIso G).hom.hom ≫ G.map (totalMonMap τ).hom
  erw [ιTotalMon_totalMonMap_hom_assoc, ιTotalMon_totalMonCompIso_hom,
    ιTotalMon_totalMonCompIso_hom_assoc, ← G.map_comp (F.ιTotalMon i) (totalMonMap τ).hom,
    ιTotalMon_totalMonMap_hom τ i, G.map_comp]
  rfl

end CategoryTheory.Functor
