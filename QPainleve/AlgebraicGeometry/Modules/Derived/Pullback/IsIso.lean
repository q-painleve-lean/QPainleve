/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Composition

/-! # Derived pullback and direct image along scheme isomorphisms -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : X ⟶ Y) [IsIso f]

instance : f.derivedPullback.IsEquivalence :=
  .mk' (inv f).derivedPullback
    ((derivedPullbackCompIso (inv f) f).symm ≪≫
      (IsIso.inv_hom_id f).derivedPullbackCongr ≪≫ Y.derivedPullbackId).symm
    ((derivedPullbackCompIso f (inv f)).symm ≪≫
      (IsIso.hom_inv_id f).derivedPullbackCongr ≪≫ X.derivedPullbackId)

instance : f.totalDirectImage.IsEquivalence :=
  f.derivedPullbackAdj.toEquivalence.isEquivalence_inverse

/-- Direct image along an isomorphism agrees with pullback along its inverse. -/
def totalDirectImageIsoDerivedPullbackInv : f.totalDirectImage ≅ (inv f).derivedPullback :=
  (rightUnitor _).symm ≪≫
    isoWhiskerLeft _ ((derivedPullbackCompIso (inv f) f).symm ≪≫
      (IsIso.inv_hom_id f).derivedPullbackCongr ≪≫ Y.derivedPullbackId).symm ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight (asIso f.derivedPullbackAdj.counit) _ ≪≫
    leftUnitor _

@[reassoc, simp]
theorem totalDirectImageIsoDerivedPullbackInv_hom_app (K : DerivedCategory X.Modules) :
    f.totalDirectImageIsoDerivedPullbackInv.hom.app K =
      Y.derivedPullbackId.inv.app (f.totalDirectImage.obj K) ≫
        (IsIso.inv_hom_id f).derivedPullbackCongr.inv.app (f.totalDirectImage.obj K) ≫
        (derivedPullbackCompIso (inv f) f).hom.app (f.totalDirectImage.obj K) ≫
        (inv f).derivedPullback.map (f.derivedPullbackAdj.counit.app K) := by
  simp [totalDirectImageIsoDerivedPullbackInv]

@[reassoc, simp]
theorem totalDirectImageIsoDerivedPullbackInv_inv_app (K : DerivedCategory X.Modules) :
    f.totalDirectImageIsoDerivedPullbackInv.inv.app K =
      (inv f).derivedPullback.map (inv (f.derivedPullbackAdj.counit.app K)) ≫
        (derivedPullbackCompIso (inv f) f).inv.app (f.totalDirectImage.obj K) ≫
        (IsIso.inv_hom_id f).derivedPullbackCongr.hom.app (f.totalDirectImage.obj K) ≫
        Y.derivedPullbackId.hom.app (f.totalDirectImage.obj K) := by
  simp [totalDirectImageIsoDerivedPullbackInv]

end AlgebraicGeometry.Scheme.Hom
