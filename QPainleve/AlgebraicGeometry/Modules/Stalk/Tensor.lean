/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-! # Tensor products of linear stalks -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X)

/-- The stalk of the tensor product is the tensor product of the linear stalks. -/
def linearStalkTensorIso (M N : X.Modules) :
    (linearStalkFunctor x).obj (M ⊗ N) ≅
      (linearStalkFunctor x).obj M ⊗ (linearStalkFunctor x).obj N :=
  (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).toModuleIso

theorem linearStalkTensorIso_hom (M N : X.Modules) :
    (linearStalkTensorIso x M N).hom =
      (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).toModuleIso.hom := by rfl

theorem linearStalkTensorIso_inv (M N : X.Modules) :
    (linearStalkTensorIso x M N).inv =
      (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).toModuleIso.inv := by rfl

/-- The tensor comparison on stalks is natural in both sheaf arguments. -/
@[reassoc]
lemma linearStalkTensorIso_inv_naturality {M N M' N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') :
    (linearStalkTensorIso x M N).inv ≫ (linearStalkFunctor x).map (f ⊗ₘ g) =
      ((linearStalkFunctor x).map f ⊗ₘ (linearStalkFunctor x).map g) ≫
        (linearStalkTensorIso x M' N').inv := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext m n
  exact TauCeti.SheafOfModules.stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul
    X.sheaf M N x f g m n

@[reassoc]
lemma linearStalkTensorIso_hom_naturality {M N M' N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') :
    (linearStalkFunctor x).map (f ⊗ₘ g) ≫ (linearStalkTensorIso x M' N').hom =
      (linearStalkTensorIso x M N).hom ≫
        ((linearStalkFunctor x).map f ⊗ₘ (linearStalkFunctor x).map g) := by
  rw [← cancel_epi (linearStalkTensorIso x M N).inv,
    linearStalkTensorIso_inv_naturality_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
