/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Naturality of the projection formula in the coefficient bundle -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The ordinary projection isomorphism respects maps of coefficient bundles. -/
@[reassoc]
lemma pushforwardTensorLeftIso_hom_naturality_left
    {V W : FiniteLocallyFreeSheaf Y} (φ : V ⟶ W) (N : X.Modules) :
    φ.hom ▷ (pushforward f).obj N ≫ (pushforwardTensorLeftIso f W).hom.app N =
      (pushforwardTensorLeftIso f V).hom.app N ≫
        (pushforward f).map (((pullback f).map φ).hom ▷ N) := by
  have h := (tensorRight N ⋙ pushforward f).map_commSq
    (CommSq.mk ((pullbackCompιIso f).inv.naturality φ))
  have a := CommSq.mk (f.tensorPushforwardHom_naturality_left φ.hom N)
  simpa only [pushforwardTensorLeftIso_hom_app, pullbackCompιIso_inv_app, eqToHom_map]
    using! (a.vert_comp h).w

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
