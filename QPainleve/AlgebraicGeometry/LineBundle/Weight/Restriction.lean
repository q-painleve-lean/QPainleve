/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Basic

/-!
# Restriction of weight evaluations to a test scheme

The inverse equivalence between iterated slices and the slice of the underlying scheme
allows the same weights to be evaluated on points of the restricted group sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (U : Over S)

/-- Restrict character evaluation to a test scheme using the equivalence of slice sites. -/
def overScheme :
    WeightEvaluation ((U.iteratedSliceBackward.sheafPushforwardContinuous GrpCat.{u + 1}
      (J.over U.left) ((J.over S).over U)).obj (G.over U)) M where
  eval T := χ.eval ((Over.map U.hom).obj T)
  naturality f g m := χ.naturality ((Over.map U.hom).map f) g m

/-- A point on the slice has the same weights as the corresponding point over the base. -/
@[simp] theorem overScheme_eval (T : Over U.left)
    (g : G.obj.obj (op ((Over.map U.hom).obj T))) :
    (χ.overScheme U).eval T g = χ.eval ((Over.map U.hom).obj T) g := by rfl

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
