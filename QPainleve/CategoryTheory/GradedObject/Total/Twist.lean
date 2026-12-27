/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.GradedObject.Monoidal
public import QPainleve.CategoryTheory.Monoidal.FactorSet

/-!
# Commutation of homogeneous summands in a twist
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory GradedObject Multiplicative TauCeti

namespace CategoryTheory.Functor

variable {M : Type} [AddCommMonoid M] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C]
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
  {R : Type*} [CommSemiring R] (F : Discrete (Multiplicative M) ⥤ C) [F.LaxBraided]
  (ρ : R →* End (𝟙_ C)) (a : Multiplicative M → Multiplicative M → Rˣ) [IsFactorSet a]

local notation "T" => (F.twist ρ a)

@[reassoc] private theorem map_ιTotalMon_twist {i j : M}
    (e : Discrete.mk (ofAdd i) ⟶ Discrete.mk (ofAdd j)) :
    (T).map e ≫ (T).ιTotalMon j = (T).ιTotalMon i := by
  obtain rfl : i = j := ofAdd.injective (Discrete.eq_of_hom e)
  rw [Subsingleton.elim e (𝟙 _), (T).map_id, Category.id_comp]

/-- For a braided family, the ratio of the two factors gives the commutation
scalar on each pair of homogeneous summands in the twisted total algebra. -/
theorem ιTotalMon_twist_mul_comm (i j : M) (c : Rˣ)
    (hc : a (ofAdd i) (ofAdd j) = c * a (ofAdd j) (ofAdd i)) :
    ((T).ιTotalMon i ⊗ₘ (T).ιTotalMon j) ≫ MonObj.mul (X := (T).totalMon.X) =
      (β_ _ _).hom ≫ ((T).ιTotalMon j ⊗ₘ (T).ιTotalMon i) ≫ MonObj.mul (X := (T).totalMon.X) ≫
        (scalarRightHom (T).totalMon.X (ρ c)).asHom := by
  let m := Discrete.mk (ofAdd i)
  let n := Discrete.mk (ofAdd j)
  rw [← Category.assoc ((T).ιTotalMon j ⊗ₘ (T).ιTotalMon i),
    ιTotalMon_tensorHom_ιTotalMon_mul, ιTotalMon_tensorHom_ιTotalMon_mul, twist_μ, twist_μ]
  erw [Category.assoc, Category.assoc, Category.assoc,
    End.scalarRightHom_naturality _ ((T).ιTotalMon (i + j)),
    End.scalarRightHom_naturality_assoc _ ((T).ιTotalMon (j + i)), hc, Units.val_mul,
    map_mul, map_mul, End.mul_asHom]
  erw [← LaxBraided.braided_assoc (F := F) m n,
    map_ιTotalMon_twist_assoc F ρ a (i := i + j) (j := j + i)]
  rfl

end CategoryTheory.Functor
