/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-! # Linear stalks of associated sheaves -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.tilde

variable {R : CommRingCat.{u}} (p : PrimeSpectrum.Top R)

open scoped TensorProduct

/-- On associated sheaves the linear stalk functor is extension to the local ring. -/
def extendScalarsIsoStalkFunctor :
    letI : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
    ModuleCat.extendScalars (algebraMap R ((Spec R).presheaf.stalk p)) ≅
      tilde.functor R ⋙ Scheme.Modules.linearStalkFunctor (X := Spec R) p := by
  letI : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · letI := Scheme.Modules.stalkModule (X := Spec R) (tilde M) p
    haveI := isScalarTower_stalk M p
    exact (isBaseChange_toStalk M p).equiv.toModuleIso
  · intro M N f
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    let := Scheme.Modules.stalkModule (X := Spec R) (tilde M) p
    let := Scheme.Modules.stalkModule (X := Spec R) (tilde N) p
    have := isScalarTower_stalk M p
    have := isScalarTower_stalk N p
    change (isBaseChange_toStalk N p).equiv (1 ⊗ₜ[R] f m) =
      PresheafOfModules.stalkMapCommRing p (tilde.map f).val
        ((isBaseChange_toStalk M p).equiv (1 ⊗ₜ[R] m))
    erw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul,
      ← Scheme.Modules.Hom.stalkₗ_eq_stalkMapCommRing (tilde.map f) p]
    change tilde.toStalk N p (f m) = (tilde.map f).stalkₗ p (tilde.toStalk M p m)
    erw [toStalk_apply, toStalk_apply, Scheme.Modules.Hom.stalkₗ_germ,
      TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen]
    rfl

/-- A pure tensor maps to the corresponding multiple of the germ. -/
@[simp]
theorem extendScalarsIsoStalkFunctor_hom_app_tmul
    (M : ModuleCat.{u} R) (r : (Spec R).presheaf.stalk p) (m : M) :
    letI : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
    letI := Scheme.Modules.stalkModule (X := Spec R) (tilde M) p
    dsimp% ((extendScalarsIsoStalkFunctor p).hom.app M) (r ⊗ₜ[R] m) = r • toStalk M p m := by
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  let := Scheme.Modules.stalkModule (X := Spec R) (tilde M) p
  have := isScalarTower_stalk M p
  exact (isBaseChange_toStalk M p).equiv_tmul r m

end AlgebraicGeometry.tilde
