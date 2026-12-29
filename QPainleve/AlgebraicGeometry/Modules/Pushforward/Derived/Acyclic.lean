/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-! # Acyclic sheaves and the comparison with derived direct image -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

open DerivedCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules]

/-- The canonical comparison from ordinary to derived direct image for
a sheaf with vanishing positive higher direct images. -/
noncomputable def totalDirectImageSingleIso (M : X.Modules)
    (hM : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj M)) :
    (singleFunctor Y.Modules 0).obj ((pushforward f).obj M) ≅
      f.totalDirectImage.obj ((singleFunctor X.Modules 0).obj M) :=
  (pushforward f).rightDerivedFunctorSingleIso M hM

@[simp] theorem totalDirectImageSingleIso_hom (M : X.Modules)
    (hM : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj M)) :
    (f.totalDirectImageSingleIso M hM).hom =
      ((pushforward f).rightDerivedFunctorSingleUnit 0).app M := by
  exact (pushforward f).rightDerivedFunctorSingleIso_hom M hM

/-- If the derived direct image of a sheaf vanishes, all of its cohomology vanishes. -/
theorem subsingleton_cohomology_of_isZero_totalDirectImage (M : X.Modules)
    (h : IsZero (f.totalDirectImage.obj ((singleFunctor X.Modules 0).obj M))) (q : ℕ) :
    Subsingleton (Cohomology M q) := by
  have H := ((pushforward f).isZero_rightDerivedFunctor_singleFunctor_obj_iff M).mp h
  have h₀ := (f.higherDirectImageZeroIso.app M).isZero_iff.mp (H 0)
  exact (f.subsingleton_cohomology_pushforward_iff_of_isZeroHigherDirectImage M
    (fun n ↦ H (n + 1)) q).mp
    (AddCommGrpCat.isZero_iff_subsingleton.mp ((cohomologyFunctor Y q).map_isZero h₀))

end AlgebraicGeometry.Scheme.Hom
