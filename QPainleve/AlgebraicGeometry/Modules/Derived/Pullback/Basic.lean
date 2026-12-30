/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback

/-! # Unbounded derived pullback of scheme modules by K-flat resolutions -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local notation "F" =>
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ))
local notation "W" => HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)

variable [HasDerivedCategory.{v} X.Modules]

/-- Pullback carries quasi-isomorphisms between K-flat complexes to
quasi-isomorphisms, so the K-flat localizer derives it. -/
theorem derives_pullback :
    (CochainComplex.KFlat.localizerMorphism Y.Modules).Derives
      (F ⋙ Q (C := X.Modules)) := by
  rw [LocalizerMorphism.Derives, CochainComplex.KFlat.localizerMorphism_functor]
  intro K L g hg
  have : QuasiIso g.hom := (CochainComplex.KFlat.quasiIso_iff g).mp hg
  simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_obj]
  infer_instance

instance : (F ⋙ Q (C := X.Modules)).HasLeftDerivedFunctor W := by
  have := (f.derives_pullback).hasPointwiseLeftDerivedFunctor
  infer_instance

variable [HasDerivedCategory.{w} Y.Modules]

/-- The comparison with termwise pullback on complexes, transported from the
homotopy category along the canonical quotient isomorphisms. -/
def derivedPullbackComplexCounit : Q ⋙ f.derivedPullback ⟶ F ⋙ Q :=
  whiskerRight (quotientCompQhIso Y.Modules).inv _ ≫ (associator _ _ _).hom ≫
    whiskerLeft _ f.derivedPullbackCounit ≫ (associator _ _ _).inv ≫
    whiskerRight ((Scheme.Modules.pullback f).mapHomotopyCategoryFactors (.up ℤ)).hom _ ≫
    (associator _ _ _).hom ≫ whiskerLeft _ (quotientCompQhIso X.Modules).hom

@[reassoc]
lemma derivedPullbackComplexCounit_app (K : CochainComplex Y.Modules ℤ) :
    f.derivedPullbackComplexCounit.app K =
      f.derivedPullback.map ((quotientCompQhIso _).inv.app K) ≫
        f.derivedPullbackCounit.app ((HomotopyCategory.quotient _ _).obj K) ≫
        (quotientCompQhIso _).hom.app ((F).obj K) := by
  have h : ((Scheme.Modules.pullback f).mapHomotopyCategoryFactors (.up ℤ)).hom.app K = 𝟙 _ := rfl
  simp [derivedPullbackComplexCounit, h]

instance isIso_derivedPullbackComplexCounit_app (K : CochainComplex Y.Modules ℤ) [K.IsKFlat] :
    IsIso (f.derivedPullbackComplexCounit.app K) := by
  rw [derivedPullbackComplexCounit_app]
  infer_instance

instance : f.derivedPullback.IsLeftDerivedFunctor f.derivedPullbackComplexCounit W := by
  apply f.derives_pullback.isLeftDerivedFunctor_of_isIso
  intro K
  erw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  infer_instance

/-- A K-flat resolution computes the comparison with ordinary pullback:
the comparison is invertible exactly when the augmentation remains a quasi-isomorphism. -/
theorem isIso_derivedPullbackComplexCounit_app_iff_quasiIso_map
    {L K : CochainComplex Y.Modules ℤ} (π : L ⟶ K) [L.IsKFlat] [QuasiIso π] :
    IsIso (f.derivedPullbackComplexCounit.app K) ↔ QuasiIso ((F).map π) := by
  rw [← isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff
    (f.derivedPullback.map (Q.map π)) (f.derivedPullbackComplexCounit.app K)]
  have h := f.derivedPullbackComplexCounit.naturality π
  simp only [Functor.comp_map] at h
  rw [h, isIso_comp_left_iff]

end AlgebraicGeometry.Scheme.Hom
