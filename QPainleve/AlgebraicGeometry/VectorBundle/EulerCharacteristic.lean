/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # The projection formula for truncated Euler characteristics -/

public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {C : Scheme.{u}} [C.Over (Spec (.of k))]
  (i : C ⟶ X) [IsAffineHom i] [i.IsOver (Spec (.of k))]

/-- The projection formula computes the truncated Euler characteristic on the source
of an affine morphism. -/
theorem eulerCharBelow_tensor_pushforward_eq_pullback_tensor
    (E : FiniteLocallyFreeSheaf X) (M : C.Modules) [M.IsQuasicoherent] (b : ℕ) :
    eulerCharBelow k X (E.obj ⊗ (pushforward i).obj M) b =
      eulerCharBelow k C ((pullback i).obj E.obj ⊗ M) b := by
  let e : E.obj ⊗ (pushforward i).obj M ≅
      (pushforward i).obj ((pullback i).obj E.obj ⊗ M) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app M ≪≫
      (pushforward i).mapIso (whiskerRightIso
        ((FiniteLocallyFreeSheaf.pullbackCompιIso i).app E) M)
  rw [eulerCharBelow_congr k e, i.eulerCharBelow_pushforward_of_isAffineHom]

end AlgebraicGeometry.Scheme.Modules
