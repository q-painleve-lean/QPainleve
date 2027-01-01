/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Isomorphism
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf.Presentation

/-! # Comparing local isomorphism on affine tests -/

public section

open CategoryTheory Opposite

open Bicategory AlgebraicGeometry TauCeti.FunctorOfPoints TauCeti.CommAlgCat

universe u v w

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {R : Type u} [CommRing R]
    {F G : LocallyDiscrete (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ᵖ Cat.{v, w}}
    (η : F ⟶ G)

local notation "Jbig" => Scheme.fppfTopology.over (Spec (CommRingCat.of R))
local notation "Sp" => algSpec (CommRingCat.of R)

/-- A map locally injective on classes preserves and reflects local
isomorphism after every extension of the test algebra. -/
theorem fppfLocally_isomorphicOver_iff
    [Presheaf.IsLocallyInjective Jbig η.moduliFunctorMap]
    {A : CommAlgCat.{u} R} (x y : F.obj (.mk (op ((Sp).obj (op A)))))
    (B : Type u) [CommRing B] [Algebra A B] :
    FppfLocally (G.IsomorphicOver (Sp) ((η.app _).toFunctor.obj x)
      ((η.app _).toFunctor.obj y)) B ↔ FppfLocally (F.IsomorphicOver (Sp) x y) B := by
  have := (isLocallyInjective_algSpec_fppfTopologyAlgebraic_iff η.moduliFunctorMap).mpr
    inferInstance
  exact η.fppfLocally_isomorphicOver_iff_of_whisker (Sp) x y B

end CategoryTheory.Pseudofunctor.StrongTrans
