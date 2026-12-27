/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
import QPainleve.AlgebraicGeometry.LineBundle.GlobalGeneration
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Finite
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf

/-!
# Ampleness of globally generated line bundles positive on curves

A globally generated line bundle on a proper scheme over a field is ample if its
degree is positive on each integral closed curve. Its sections define a morphism
to projective space, and positive degree rules out curves in its fibers. This is
the last step of the proof of Nakai–Moishezon in
[Debarre, *Introduction to Mori Theory*, Theorem 4.1](https://www.math.ens.psl.eu/~debarre/M2.pdf).
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Generating sections of a line bundle that has positive degree on every integral closed
curve give a finite morphism to projective space, with the original class as the pullback
of the hyperplane class. -/
theorem exists_finite_toProjectiveSpace_of_intersectionNumber_pos
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (L : InvertibleSheaf X) {ι : Type u} [Finite ι]
    (s : ι → Γ(L.obj, ⊤)) (hcover : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)
    (hpos : ∀ {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
      (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
        0 < LineBundleClass.intersectionNumber k i (LineBundleClass.mk L)) :
    let A := MvPolynomial.homogeneousSubmodule ι k
    let H : InvertibleSheaf (Proj A) := ⟨Proj.twistingSheaf A 1, inferInstance⟩
    ∃ p : X ⟶ Proj A, p ≫ Proj.toSpecCoeff A = X ↘ Spec (.of k) ∧ IsFinite p ∧
      LineBundleClass.pullback p (LineBundleClass.mk H) = LineBundleClass.mk L := by
  intro A H
  let f := X ↘ Spec (.of k)
  let c := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  let p := L.projectiveMap s c hcover
  have hcomp : p ≫ Proj.toSpecCoeff A = f := L.projectiveMap_appTop_toSpecCoeff s hcover f
  have : IsProper p := L.isProper_projectiveMap_appTop s hcover f
  have : IsProper (Proj.toSpecCoeff A) := by
    rw [← Proj.over_polynomial]
    infer_instance
  have : CompactSpace (Proj A) := QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff A)
  have hclass : LineBundleClass.pullback p (LineBundleClass.mk H) = LineBundleClass.mk L := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨L.projectiveMapPullbackTwistingSheafIso s c hcover⟩
  refine ⟨p, hcomp, p.isFinite_of_intersectionNumber_pullback_pos (k := k)
    (LineBundleClass.mk H) ?_, hclass⟩
  intro C _ _ _ i _ hi hdim
  have : C.IsCurveOver k := ⟨hdim⟩
  rw [hclass]
  exact hpos i hi

/-- A globally generated ample line bundle with a three-dimensional space of global
sections on a proper scheme defines a finite morphism to the projective plane, with pullback
of the hyperplane bundle equal to the original bundle. -/
theorem exists_finite_to_projectivePlane
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (L : InvertibleSheaf X)
    (hA : (LineBundleClass.mk L).IsAmple) (hglob : L.IsGloballyGenerated)
    (hnum : Module.finrank k Γ(L.obj, ⊤) = 3) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 3)) k
    let H : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
    ∃ f : X ⟶ Proj 𝒜, f ≫ Proj.toSpecCoeff 𝒜 = X ↘ Spec (.of k) ∧ IsFinite f ∧
      LineBundleClass.pullback f (LineBundleClass.mk H) = LineBundleClass.mk L := by
  intro 𝒜 H
  have : Module.Finite k Γ(L.obj, ⊤) := Module.finite_of_finrank_pos (hnum.symm ▸ by decide)
  let b : Module.Basis (ULift.{u} (Fin 3)) k Γ(L.obj, ⊤) :=
    (Module.finBasisOfFinrankEq k Γ(L.obj, ⊤) hnum).reindex Equiv.ulift.symm
  have hcover := hglob.iSup_nonvanishingLocus_basis_eq_top b
  refine L.exists_finite_toProjectiveSpace_of_intersectionNumber_pos b hcover ?_
  intro C _ _ i _ _
  exact hA.intersectionNumber_pos (k := k) i (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
