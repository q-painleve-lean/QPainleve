/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
public import TauCeti.AlgebraicGeometry.Modules.Pullback.KFlat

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

/-- The total left derived pullback `Lf^*` of module sheaves. -/
def derivedPullback : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  (F ⋙ Q).totalLeftDerived Q W

/-- Comparison from derived pullback to termwise pullback. -/
def derivedPullbackCounit : Q ⋙ f.derivedPullback ⟶ F ⋙ Q :=
  (F ⋙ Q).totalLeftDerivedCounit Q W

instance : f.derivedPullback.IsLeftDerivedFunctor f.derivedPullbackCounit W := by
  dsimp only [derivedPullback, derivedPullbackCounit]
  infer_instance

instance isIso_derivedPullbackCounit_app (P : CochainComplex Y.Modules ℤ) [P.IsKFlat] :
    IsIso (f.derivedPullbackCounit.app P) := by
  have h := f.derives_pullback.isIso' f.derivedPullbackCounit (CochainComplex.KFlat.mk P)
  have e : (CochainComplex.KFlat.localizerMorphism Y.Modules).functor.obj
      (CochainComplex.KFlat.mk P) = P := by simp
  rwa [NatTrans.isIso_app_iff_of_iso f.derivedPullbackCounit (eqToIso e)] at h

/-- A K-flat resolution computes the comparison with ordinary pullback:
the comparison is invertible exactly when the augmentation remains a quasi-isomorphism. -/
theorem isIso_derivedPullbackCounit_app_iff_quasiIso_map
    {L K : CochainComplex Y.Modules ℤ} (π : L ⟶ K) [L.IsKFlat] [QuasiIso π] :
    IsIso (f.derivedPullbackCounit.app K) ↔ QuasiIso ((F).map π) := by
  rw [← isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff
    (f.derivedPullback.map (Q.map π)) (f.derivedPullbackCounit.app K)]
  have h := f.derivedPullbackCounit.naturality π
  simp only [Functor.comp_map] at h
  rw [h, isIso_comp_left_iff]

end AlgebraicGeometry.Scheme.Hom
