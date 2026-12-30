/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-! # Linear stalks of restrictions along open immersions -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)

/-- Taking a linear stalk after restriction amounts to transporting the original stalk
along the inverse isomorphism of local rings, naturally in the module sheaf. -/
def restrictLinearStalkNatIso :
    restrictFunctor f ⋙ linearStalkFunctor x ≅
      linearStalkFunctor (f x) ⋙
        ModuleCat.restrictScalars (inv (f.stalkMap x)).hom := by
  refine NatIso.ofComponents (fun M ↦ (restrictStalkLinearEquiv f M x).toModuleIso) ?_
  intro M N φ
  ext m
  change restrictStalkLinearEquiv f N x
    ((linearStalkFunctor x).map ((restrictFunctor f).map φ) m) =
    (linearStalkFunctor (f x)).map φ (restrictStalkLinearEquiv f M x m)
  erw [restrictStalkLinearEquiv_apply, restrictStalkLinearEquiv_apply]
  erw [SheafOfModules.stalkFunctor_map_apply, SheafOfModules.stalkFunctor_map_apply,
    PresheafOfModules.coe_stalkMapCommRing, PresheafOfModules.coe_stalkMapCommRing]
  exact ConcreteCategory.congr_hom ((restrictStalkNatIso f x).hom.naturality φ) m

/-- The component acts by the usual identification of stalks under restriction. -/
@[simp]
theorem restrictLinearStalkNatIso_hom_app_apply (M : Y.Modules)
    (m : (M.restrict f).presheaf.stalk x) :
    dsimp% (restrictLinearStalkNatIso f x).hom.app M m = restrictStalkLinearEquiv f M x m :=
  (rfl)

/-- The inverse component acts by the inverse identification of stalks. -/
@[simp]
theorem restrictLinearStalkNatIso_inv_app_apply (M : Y.Modules)
    (m : M.presheaf.stalk (f x)) :
    dsimp% (restrictLinearStalkNatIso f x).inv.app M m =
      (restrictStalkLinearEquiv f M x).symm m :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
