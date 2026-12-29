/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology
import QPainleve.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import QPainleve.AlgebraicGeometry.Curves.RationalTree.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-! # Cohomology of a line bundle of degree at least minus one on a projective line -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- All cohomology groups of a line bundle restricted to a projective-line subscheme
vanish when the intersection number is `-1`. -/
theorem subsingleton_cohomology_tensor_pushforwardSubscheme_of_projectiveLine_neg_one
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]
    (h : intersectionNumber k I.subschemeι (LineBundleClass.mk L) = -1) (n : ℕ) :
    Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) n) := by
  let t := I.cohomologyTensorPushforwardSubschemeEquivTwistingSheaf e L n
  apply t.toEquiv.subsingleton_congr.mpr
  rw [intersectionNumber_comp_of_isIso e.hom HomIsOver.comp_over, h]
  cases n with
  | zero =>
    exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
      (by decide) (Pi.basisFun k (Fin 2))
  | succ n =>
    exact (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by decide) (Nat.succ_pos n)

/-- This includes the acyclic degree `-1` case, as well as all nonnegative degrees. -/
theorem hasCohomologyInDegreeZero_of_projectiveLine
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]
    {d : ℕ} (h : intersectionNumber k I.subschemeι (LineBundleClass.mk L) = (d : ℤ) - 1) :
    HasCohomologyInDegreeZero k (L.obj ⊗ I.pushforwardSubscheme) d := by
  cases d with
  | zero =>
    rw [HasCohomologyInDegreeZero.zero_iff]
    exact subsingleton_cohomology_tensor_pushforwardSubscheme_of_projectiveLine_neg_one L e
      (by simpa using h)
  | succ d =>
    have H : HasNonnegativeTreeDegree k L I d :=
      .line e (by rw [intersectionNumber_comp_of_isIso e.hom HomIsOver.comp_over, h]; simp)
    exact H.hasCohomologyInDegreeZero

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- The arithmetic Euler characteristic of the projective line is one. -/
theorem eulerCharBelow_one (k : Type u) [Field k] :
    LineBundleClass.eulerCharBelow k (X := projectiveLine k) 1 2 = 1 := by
  rw [LineBundleClass.eulerCharBelow_one,
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k
      (bijective_baseRingToGlobalSections k).surjective, genus_eq_zero, Nat.cast_zero, sub_zero]

end TauCeti.AlgebraicGeometry.projectiveLine
