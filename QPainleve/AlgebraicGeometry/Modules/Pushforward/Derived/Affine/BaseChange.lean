/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tilde.TotalDirectImage
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Pushout

/-! # Base change for unbounded quasi-coherent complexes on affine schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace CategoryTheory.IsPushout

variable {R A S B : CommRingCat.{u}} {f : R ⟶ A} {g : R ⟶ S} {p : A ⟶ B} {q : S ⟶ B}
    [HasDerivedCategory.{v} (Spec R).Modules] [HasDerivedCategory.{w} (Spec A).Modules]
    [HasDerivedCategory.{v'} (Spec S).Modules] [HasDerivedCategory.{w'} (Spec B).Modules]
    (H : IsPushout f g p q)

local notation "P" e:arg => Scheme.Hom.derivedPullback (Spec.map e)
local notation "D" e:arg => Scheme.Hom.totalDirectImage (Spec.map e)
local notation "T" R:arg => Functor.mapDerivedCategory (tilde.functor R)
local notation "U" f:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (CommRingCat.Hom.hom f))
local notation "E" f:arg => derivedExtendScalars (CommRingCat.Hom.hom f)

include H

/-- On a cartesian square of spectra the total direct image commutes with
derived pullback on quasi-coherent complexes if either map to the base is flat. -/
theorem nonempty_iso_totalDirectImage_derivedPullback_of_flat
    (h : f.hom.Flat ∨ g.hom.Flat) :
    Nonempty ((DQCoh (Spec A)).ι ⋙ D f ⋙ P g ≅ (DQCoh (Spec A)).ι ⋙ P p ⋙ D q) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let := HasDerivedCategory.standard (ModuleCat.{u} B)
  have he : p.hom.comp f.hom = q.hom.comp g.hom := congrArg CommRingCat.Hom.hom H.w
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := (p.hom.comp f.hom).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun r ↦ congr($he r)
  have : Algebra.IsPushout R A S B := CommRingCat.isPushout_iff_isPushout.mp H
  let a : U f ⋙ E g ≅ E p ⋙ U q := derivedRestrictExtendPushoutIso R A S B
    (h.imp (fun hf ↦ RingHom.flat_algebraMap_iff.mp hf)
      (fun hg ↦ RingHom.flat_algebraMap_iff.mp hg))
  let i : T A ⋙ D f ⋙ P g ≅ T A ⋙ P p ⋙ D q :=
    (associator _ _ _).symm ≪≫ isoWhiskerRight (derivedRestrictScalarsCompTildeIso f).symm _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (derivedTildeCompDerivedPullbackIso g) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight a _ ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft _ (derivedRestrictScalarsCompTildeIso q) ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight (derivedTildeCompDerivedPullbackIso p).symm _ ≪≫ associator _ _ _
  refine ⟨(DQCoh.affineEquiv A).congrLeft.fullyFaithfulInverse.preimageIso ?_⟩
  exact (associator _ _ _).symm ≪≫ isoWhiskerRight (DQCoh.affineEquivFunctorIso A) _ ≪≫
    i ≪≫ isoWhiskerRight (DQCoh.affineEquivFunctorIso A).symm _ ≪≫ associator _ _ _

end CategoryTheory.IsPushout
