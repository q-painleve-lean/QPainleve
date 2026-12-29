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
open scoped TensorProduct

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

/-- The inverse comparison sends pure tensors to the pullback stalk equivalence. -/
@[simp↓] theorem pullbackCompLinearStalkIso_inv_app_tmul (M : X.Modules)
    (s : Y.presheaf.stalk y) (m : M.presheaf.stalk (f y)) :
    letI := (f.stalkMap y).hom.toAlgebra
    letI := stalkModule M (f y)
    (pullbackCompLinearStalkIso f y).inv.app M (s ⊗ₜ[X.presheaf.stalk (f y)] m) =
      letI : Algebra (X.presheaf.stalk (f y)) ↑(TopCat.Presheaf.stalk Y.sheaf.obj y) :=
        TauCeti.SheafOfModules.stalkAlgebra f.toRingCatSheafHom y
      TauCeti.SheafOfModules.pullbackStalkEquiv f.toRingCatSheafHom M y
        (s ⊗ₜ[X.presheaf.stalk (f y)] m) := by
  unfold pullbackCompLinearStalkIso
  generalize_proofs h
  revert h
  generalize e : f.stalkMap y = φ
  have he := (f.ringStalkMap_toRingCatSheafHom y).trans e
  clear e
  subst φ
  intro
  rfl

end AlgebraicGeometry.Scheme.Modules
