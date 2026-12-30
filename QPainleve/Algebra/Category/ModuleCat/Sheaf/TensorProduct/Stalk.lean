/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-! # Naturality of the linear stalk comparison for tensor products -/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

local notation "F" => stalkFunctor R x

/-- Tensor products commute with passage to the linear stalk, naturally in both factors. -/
def stalkFunctorTensorIso : tensor _ ⋙ F ≅ (stalkFunctor R x).prod F ⋙ tensor _ := by
  refine Iso.symm (NatIso.ofComponents (fun M ↦
    (tensorStalkEquivMonoidal R M.1 M.2 x).symm.toModuleIso) ?_)
  intro M N f
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext m n
  exact (stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul
    R M.1 M.2 x f.1 f.2 m n).symm

@[simp] theorem stalkFunctorTensorIso_hom_app
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (stalkFunctorTensorIso R x).hom.app (M, N) =
      (tensorStalkEquivMonoidal R M N x).toModuleIso.hom := by rfl

@[simp] theorem stalkFunctorTensorIso_inv_app
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (stalkFunctorTensorIso R x).inv.app (M, N) =
      (tensorStalkEquivMonoidal R M N x).toModuleIso.inv := by rfl

end SheafOfModules
