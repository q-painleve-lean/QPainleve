/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-! # Truncated Euler characteristics of twisted vector bundles -/

public section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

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

/-- Dualizing a biproduct of vector bundles and tensoring with a fixed sheaf
gives additive Euler characteristics at every cutoff with finite cohomology. -/
theorem eulerCharBelow_dual_tensor_biprod {E F G : FiniteLocallyFreeSheaf X}
    (e : G.obj ≅ E.obj ⊞ F.obj) (M : X.Modules) (b : ℕ)
    (hE : ∀ i < b, FiniteDimensional k (Cohomology (E.dual.obj ⊗ M) i))
    (hF : ∀ i < b, FiniteDimensional k (Cohomology (F.dual.obj ⊗ M) i)) :
    eulerCharBelow k X (G.dual.obj ⊗ M) b =
      eulerCharBelow k X (E.dual.obj ⊗ M) b + eulerCharBelow k X (F.dual.obj ⊗ M) b := by
  let ι := (isFiniteLocallyFree X).ι
  have := preservesBinaryBiproducts_of_preservesBinaryProducts ι
  let t : G ≅ E ⊞ F := ObjectProperty.isoMk _ (e ≪≫ (ι.mapBiprod E F).symm)
  let D := (FiniteLocallyFreeSheaf.dualEquiv (X := X)).inverse
  have := preservesBinaryBiproducts_of_preservesBinaryProducts D
  let a : G.dual ≅ E.dual ⊞ F.dual :=
    D.mapIso (t.symm.op ≪≫ biprod.opIso E F) ≪≫ D.mapBiprod _ _
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight M)
  let a' : G.dual.obj ⊗ M ≅ (E.dual.obj ⊗ M) ⊞ (F.dual.obj ⊗ M) :=
    (tensorRight M).mapIso (ι.mapIso a ≪≫ ι.mapBiprod _ _) ≪≫ (tensorRight M).mapBiprod _ _
  rw [eulerCharBelow_congr k a', eulerCharBelow_biprod k _ _ b hE hF]

end AlgebraicGeometry.Scheme.Modules
