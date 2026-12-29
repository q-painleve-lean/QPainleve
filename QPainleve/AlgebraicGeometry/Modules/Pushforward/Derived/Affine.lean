/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Vanishing
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Comparison

/-! # Cohomology of an affine direct image over an arbitrary scheme -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

/-- An affine morphism computes derived direct image on cohomology sheaves.
No boundedness or global termwise quasi-coherent model is required. -/
theorem nonempty_homology_totalDirectImage_iso [IsAffineHom f]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) :=
  f.nonempty_homology_totalDirectImage_iso_of_support_bounds hK
    (fun _ hL _ i ↦ (f.isZero_homology_totalDirectImage_iff hL i).mpr) n

end AlgebraicGeometry.Scheme.Hom
