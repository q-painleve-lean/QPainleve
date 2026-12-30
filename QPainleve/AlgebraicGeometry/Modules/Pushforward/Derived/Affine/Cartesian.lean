/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.BaseChange
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Composition
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.IsIso

/-! # Derived base change for cartesian squares of affine schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace CategoryTheory.IsPullback

local notation "P" f:arg => Scheme.Hom.derivedPullback f
local notation "D" f:arg => Scheme.Hom.totalDirectImage f
local notation "E" X:arg => Scheme.Hom.totalDirectImage (Iso.hom (Scheme.isoSpec X))

section

variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    [HasDerivedCategory.{v'} (Spec Γ(X, ⊤)).Modules]
    [HasDerivedCategory.{w'} (Spec Γ(Y, ⊤)).Modules]
    (f : X ⟶ Y)

private def directImageIsoSpec : D f ⋙ E Y ≅ E X ⋙ D (Spec.map f.appTop) :=
  (totalDirectImageCompIso _ _).symm ≪≫
    (Scheme.isoSpec_hom_naturality f).symm.totalDirectImageCongr ≪≫ totalDirectImageCompIso _ _

private def pullbackIsoSpec : P f ⋙ E X ≅ E Y ⋙ P (Spec.map f.appTop) :=
  isoWhiskerLeft _ (totalDirectImageIsoDerivedPullbackInv X.isoSpec.hom) ≪≫
    (derivedPullbackCompIso X.isoSpec.inv f).symm ≪≫
    (Scheme.isoSpec_inv_naturality f).symm.derivedPullbackCongr ≪≫
    derivedPullbackCompIso _ _ ≪≫
    isoWhiskerRight (totalDirectImageIsoDerivedPullbackInv Y.isoSpec.hom).symm _

end

/-- Unbounded base change on quasi-coherent complexes over affine schemes.
Either the morphism or the change of base may be flat. The upper left scheme
is automatically affine. -/
theorem nonempty_iso_totalDirectImage_derivedPullback_of_isAffine
    {X S Y T : Scheme.{u}} [IsAffine X] [IsAffine S] [IsAffine T]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S} (H : IsPullback p q f g)
    (h : Flat f ∨ Flat g) :
    Nonempty ((DQCoh X).ι ⋙ D f ⋙ P g ≅ (DQCoh X).ι ⋙ P p ⋙ D q) := by
  have : IsAffine Y := .of_isPullback H
  let := HasDerivedCategory.standard (Spec Γ(X, ⊤)).Modules
  let := HasDerivedCategory.standard (Spec Γ(S, ⊤)).Modules
  let := HasDerivedCategory.standard (Spec Γ(Y, ⊤)).Modules
  let := HasDerivedCategory.standard (Spec Γ(T, ⊤)).Modules
  have h' : f.appTop.hom.Flat ∨ g.appTop.hom.Flat := by
    rcases h with hf | hg
    · exact .inl f.flat_appTop
    · exact .inr g.flat_appTop
  obtain ⟨i⟩ :=
    (isPushout_appTop_of_isPullback H).nonempty_iso_totalDirectImage_derivedPullback_of_flat h'
  let J := (DQCoh X).ι
  let F := (DQCoh (Spec Γ(X, ⊤))).lift (J ⋙ E X)
    (fun K ↦ X.isoSpec.hom.totalDirectImage_mem_DQCoh K.property)
  let a : J ⋙ D f ⋙ P g ⋙ E T ≅ J ⋙ E X ⋙ D (Spec.map f.appTop) ⋙ P (Spec.map g.appTop) :=
    isoWhiskerLeft J (isoWhiskerLeft _ (pullbackIsoSpec g) ≪≫ (associator _ _ _).symm ≪≫
      isoWhiskerRight (directImageIsoSpec f) _ ≪≫ associator _ _ _)
  let b : J ⋙ P p ⋙ D q ⋙ E T ≅ J ⋙ E X ⋙ P (Spec.map p.appTop) ⋙ D (Spec.map q.appTop) :=
    isoWhiskerLeft J (isoWhiskerLeft _ (directImageIsoSpec q) ≪≫ (associator _ _ _).symm ≪≫
      isoWhiskerRight (pullbackIsoSpec p) _ ≪≫ associator _ _ _)
  refine ⟨((E T).asEquivalence.congrRight.fullyFaithfulFunctor).preimageIso ?_⟩
  exact associator _ _ _ ≪≫ isoWhiskerLeft J (associator _ _ _) ≪≫ a ≪≫
    isoWhiskerLeft F i ≪≫ b.symm ≪≫ isoWhiskerLeft J (associator _ _ _).symm ≪≫
    (associator _ _ _).symm

end CategoryTheory.IsPullback
