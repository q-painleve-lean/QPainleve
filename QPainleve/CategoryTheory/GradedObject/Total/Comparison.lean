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
variable (F : Discrete M ⥤ C) [F.LaxMonoidal]
    (G : C ⥤ D) [G.LaxMonoidal]
    [PreservesColimit (Discrete.functor (fun i : M ↦ F.obj (Discrete.mk i))) G]

private def totalComp : (F ⋙ G).totalMon.X ≅ G.obj F.totalMon.X :=
  eqToIso (F ⋙ G).totalMon_X ≪≫
    (PreservesCoproduct.iso G (fun i : M ↦ F.obj (Discrete.mk i))).symm ≪≫
    eqToIso (congrArg G.obj F.totalMon_X.symm)

@[reassoc] private theorem ι_totalComp_hom (i : M) :
    (F ⋙ G).ιTotalMon i ≫ (totalComp F G).hom = G.map (F.ιTotalMon i) := by
  let X (i : M) := F.obj (Discrete.mk i)
  change (F ⋙ G).ιTotalMon i ≫ eqToHom (F ⋙ G).totalMon_X ≫
    (PreservesCoproduct.iso G X).inv ≫ eqToHom (congrArg G.obj F.totalMon_X.symm) = _
  erw [← Category.assoc, ιTotalMon_eqToHom, PreservesCoproduct.iso_inv,
    ι_comp_sigmaComparison_assoc G X i, ← eqToHom_map G F.totalMon_X.symm, ← G.map_comp]
  change G.map (ιTotal X i ≫ eqToHom F.totalMon_X.symm) = _
  erw [
    ← F.ιTotalMon_eqToHom i, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Passing to the total algebra commutes with any lax monoidal functor
preserving the coproduct of these homogeneous objects. -/
def totalMonCompIso : (F ⋙ G).totalMon ≅ G.mapMon.obj F.totalMon := by
  refine Mon.mkIso (totalComp F G) ?_ ?_
  · change MonObj.one (X := (F ⋙ G).totalMon.X) ≫ (totalComp F G).hom =
      ε G ≫ G.map (MonObj.one (X := F.totalMon.X))
    rw [totalMon_one, totalMon_one, comp_ε, Category.assoc, Category.assoc,
      ι_totalComp_hom, G.map_comp]
  · change MonObj.mul (X := (F ⋙ G).totalMon.X) ≫ (totalComp F G).hom =
      ((totalComp F G).hom ⊗ₘ (totalComp F G).hom) ≫ μ G _ _ ≫
        G.map (MonObj.mul (X := F.totalMon.X))
    refine total_tensor_hom_ext (X := (F ⋙ G).gradedMon.X) (Y := (F ⋙ G).gradedMon.X)
      fun i j ↦ ?_
    erw [← Category.assoc, (F ⋙ G).ιTotalMon_tensorHom_ιTotalMon_mul i j,
      Category.assoc, ι_totalComp_hom, comp_μ, tensorHom_comp_tensorHom_assoc,
      ι_totalComp_hom F G i, ι_totalComp_hom F G j, μ_natural_assoc, ← G.map_comp,
      F.ιTotalMon_tensorHom_ιTotalMon_mul i j, G.map_comp, Category.assoc]
    rfl

@[reassoc (attr := simp)] theorem ιTotalMon_totalMonCompIso_hom (i : M) :
    (F ⋙ G).ιTotalMon i ≫ (F.totalMonCompIso G).hom.hom = G.map (F.ιTotalMon i) :=
  ι_totalComp_hom F G i

@[simp] theorem map_ιTotalMon_totalMonCompIso_inv (i : M) :
    G.map (F.ιTotalMon i) ≫ (F.totalMonCompIso G).inv.hom = (F ⋙ G).ιTotalMon i := by
  let e := (Mon.forget D).mapIso (F.totalMonCompIso G)
  change G.map (F.ιTotalMon i) ≫ e.inv = _
  erw [Iso.comp_inv_eq]
  exact (F.ιTotalMon_totalMonCompIso_hom G i).symm

-- Here `reassoc` leaves the left side left-associated, duplicating the base simp rule.
@[simp] theorem map_ιTotalMon_totalMonCompIso_inv_assoc (i : M) {Z : D}
    (g : (F ⋙ G).totalMon.X ⟶ Z) :
    G.map (F.ιTotalMon i) ≫ (F.totalMonCompIso G).inv.hom ≫ g = (F ⋙ G).ιTotalMon i ≫ g := by
  erw [← Category.assoc, map_ιTotalMon_totalMonCompIso_inv]

/-- The comparison is natural in monoidal maps of the family of summands. -/
@[reassoc] theorem totalMonCompIso_naturality
    {F' : Discrete M ⥤ C} [F'.LaxMonoidal]
    [PreservesColimit (Discrete.functor (fun i : M ↦ F'.obj (Discrete.mk i))) G]
    (τ : F ⟶ F') [NatTrans.IsMonoidal τ] :
    totalMonMap (whiskerRight τ G) ≫ (F'.totalMonCompIso G).hom =
      (F.totalMonCompIso G).hom ≫ G.mapMon.map (totalMonMap τ) := by
  ext1
  apply total_hom_ext (X := (F ⋙ G).gradedMon.X)
  intro i
  change (F ⋙ G).ιTotalMon i ≫ (totalMonMap (whiskerRight τ G)).hom ≫
    (F'.totalMonCompIso G).hom.hom =
    (F ⋙ G).ιTotalMon i ≫ (F.totalMonCompIso G).hom.hom ≫ G.map (totalMonMap τ).hom
  erw [ιTotalMon_totalMonMap_hom_assoc, ιTotalMon_totalMonCompIso_hom,
    ιTotalMon_totalMonCompIso_hom_assoc, ← G.map_comp (F.ιTotalMon i) (totalMonMap τ).hom,
    ιTotalMon_totalMonMap_hom τ i, G.map_comp]
  rfl

end CategoryTheory.Functor
