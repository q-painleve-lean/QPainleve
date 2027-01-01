/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Basic
public import TauCeti.RingTheory.Grassmannian.BaseChange
import QPainleve.RingTheory.Grassmannian.Comap

/-! # Flag steps on sections of affine restrictions -/

public section

open CategoryTheory AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Hom

universe u

namespace AlgebraicGeometry.Scheme

/-- For a surjection on scalar-extended sections, containment of steps of the
same corank already gives equality on the geometric restriction. -/
theorem Hom.mapsTo_affineRestrictionStep_iff_image_eq_of_surjective
    {X U V : Scheme.{u}} (j : X ⟶ U) {p : V ⟶ U} {E F : U.Modules}
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [X.Over (Spec (.of R))] [U.Over (Spec (.of R))] [V.Over (Spec (.of S))]
    [j.IsOver (Spec (.of R))] [IsAffine X] [F.IsQuasicoherent]
    (H : IsPullback p (V ↘ Spec (.of S)) (U ↘ Spec (.of R)) (Spec.algebraMap R S))
    (f : (pullback p).obj E ⟶ (pullback p).obj F)
    (hf : Function.Surjective (evaluateAffineRestriction j H f)) {k : ℕ}
    (A : Grassmannian R Γ((pullback j).obj E, ⊤) k)
    (B : Grassmannian R Γ((pullback j).obj F, ⊤) k) :
    let g := ((pullback (Limits.pullback.snd j p)).map f).app ⊤
    let a := affineRestrictionStep (S := S) (p := p) j E A.toSubmodule
    let b := affineRestrictionStep (S := S) (p := p) j F B.toSubmodule
    Set.MapsTo g a b ↔ g '' (a : Set _) = (b : Set _) := by
  dsimp only
  rw [← map_evaluateAffineRestriction_le_iff j H,
    ← map_evaluateAffineRestriction_eq_iff j H]
  simpa only [Grassmannian.toSubmodule_baseChange] using
    (A.baseChange S).map_le_iff_map_eq_of_surjective (B.baseChange S)
      hf

/-- An isomorphism taking a step into a step of equal corank on an affine
restriction takes it onto that step. -/
theorem Hom.mapsTo_affineRestrictionStep_iff_image_eq_of_isIso
    {X U V : Scheme.{u}} (j : X ⟶ U) {p : V ⟶ U} {E F : U.Modules}
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [X.Over (Spec (.of R))] [U.Over (Spec (.of R))] [V.Over (Spec (.of S))]
    [j.IsOver (Spec (.of R))] [IsAffine X] [E.IsQuasicoherent] [F.IsQuasicoherent]
    (H : IsPullback p (V ↘ Spec (.of S)) (U ↘ Spec (.of R)) (Spec.algebraMap R S))
    (f : (pullback p).obj E ⟶ (pullback p).obj F) [IsIso f] {k : ℕ}
    (A : Grassmannian R Γ((pullback j).obj E, ⊤) k)
    (B : Grassmannian R Γ((pullback j).obj F, ⊤) k) :
    let g := ((pullback (Limits.pullback.snd j p)).map f).app ⊤
    let a := affineRestrictionStep (S := S) (p := p) j E A.toSubmodule
    let b := affineRestrictionStep (S := S) (p := p) j F B.toSubmodule
    Set.MapsTo g a b ↔ g '' (a : Set _) = (b : Set _) := by
  exact mapsTo_affineRestrictionStep_iff_image_eq_of_surjective j H f
    (bijective_evaluateAffineRestriction j H f).surjective A B

end AlgebraicGeometry.Scheme
