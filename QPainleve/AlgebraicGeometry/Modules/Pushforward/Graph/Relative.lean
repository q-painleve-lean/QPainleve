/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver

/-! # The varying graph on the slice of points over the base -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "π" => Over.forget (Over.mk f)
local notation "B" => Over.pullback f ⋙ Over.forget X

/-- The universal graph on the iterated slice of relative points. -/
@[expose] def relativeGraph : π ⋙ Over.forget S ⟶ π ⋙ B where
  app T := graphSection T.hom
  naturality {T U} a := by
    change a.left.left ≫ graphSection U.hom = graphSection T.hom ≫ baseChangeMap f a.left
    rw [← graphSection_comp_baseChangeMap, Over.w]

@[simp] theorem relativeGraph_app (T : Over (Over.mk f)) :
    (relativeGraph f).app T = graphSection T.hom := by rfl

theorem relativeGraph_equifibered : NatTrans.Equifibered (relativeGraph f) := by
  intro T U a
  have H := (isPullback_graphSection a.left U.hom).flip
  rw [Over.w] at H
  exact H

instance (T : Over (Over.mk f)) : IsImmersion ((relativeGraph f).app T) :=
  (graphSection T.hom).isImmersion_of_comp_eq_id (graphSection_fst T.hom)

variable [IsAffineHom (Limits.pullback.diagonal f)]

instance (T : Over (Over.mk f)) : IsAffineHom ((relativeGraph f).app T) := by
  rw [relativeGraph_app]
  infer_instance

theorem isIso_pushforwardBaseChange_relativeGraph {T U : Over (Over.mk f)} (a : T ⟶ U)
    (M : U.left.left.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange ⟨(relativeGraph f).naturality a⟩).app M) := by
  exact isIso_pushforwardBaseChange_app_of_isAffineHom (relativeGraph_equifibered f a) M

/-- Points over the base equipped with a line on their source. -/
abbrev pointsWithLine :=
  ((linesOn (π ⋙ Over.forget S)).fullsubcategory.core).sigmaOver

/-- Direct image along the varying relative graph, on the slice. -/
@[expose] def relativeGraphPushforward :
    (linesOn (π ⋙ Over.forget S)).fullsubcategory.core ⟶ (overDiagram (π ⋙ B)).core :=
  (diagramPushforward (relativeGraph f) (linesOn (π ⋙ Over.forget S)) (fun {i _} a M ↦ by
    have hM : M.obj.IsQuasicoherent :=
      InvertibleSheaf.isInvertible_le_isQuasicoherent i.as.unop.left.left _ M.property
    exact @isIso_pushforwardBaseChange_relativeGraph X S f _ _ _ a.as.unop M.obj hM)).core

end AlgebraicGeometry.Scheme.Modules
