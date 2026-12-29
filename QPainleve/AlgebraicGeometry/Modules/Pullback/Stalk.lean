/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Pullback on linear stalks -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y)

/-- Pulling back a sheaf and taking a stalk is extension of scalars on the
original stalk, naturally in the sheaf. No flatness is needed. -/
def pullbackCompLinearStalkIso :
    pullback f ⋙ linearStalkFunctor y ≅
      linearStalkFunctor (f y) ⋙ ModuleCat.extendScalars (f.stalkMap y).hom := by
  rw [← f.ringStalkMap_toRingCatSheafHom y]
  refine Iso.symm (NatIso.ofComponents (fun M ↦
    (TauCeti.SheafOfModules.pullbackStalkEquiv f.toRingCatSheafHom M y).toModuleIso) ?_)
  intro M N g
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  exact TauCeti.SheafOfModules.pullbackStalkEquiv_naturality_apply
    f.toRingCatSheafHom M y g 1 m

end AlgebraicGeometry.Scheme.Modules
