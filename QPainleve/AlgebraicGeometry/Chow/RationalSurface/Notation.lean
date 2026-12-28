/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.AffineSpace.Dimension
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial
public import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Local instances for smooth projective rational surfaces

Open the `QPainleve.RationalSurface` scope to use `withRationalSurface[k,X,t]`
in a declaration or proof. The notation supplies the instances for divisor
and intersection theory without adding them to the hypotheses.
-/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace QPainleve.RationalSurface

/-- Supply the instances used for intersection theory on a smooth rational surface. -/
public noncomputable abbrev withInstances (k : Type*) [Field k] (X : Scheme) [X.Over (Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [Scheme.IsRationalOver (X ↘ Spec (.of k))] {α : Sort*}
    (body : [Smooth (X ↘ Spec (.of k))] → [IsIntegral X] → [IsNoetherian X] →
      [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] → α) : α := by
  let f := X ↘ Spec (CommRingCat.of k)
  letI : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  letI : IsIntegral X := (inferInstance : Scheme.IsRationalOver f).isIntegral_of_smooth
  letI : IsNoetherian X := isNoetherian_of_finiteType f
  letI : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    f.uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  exact body

/-- Elaborate a term with the geometric instances of a smooth projective rational surface. -/
scoped notation "withRationalSurface[" k "," X "," body "]" =>
  withInstances k X (fun [_] [_] [_] [_] ↦ body)

end QPainleve.RationalSurface
