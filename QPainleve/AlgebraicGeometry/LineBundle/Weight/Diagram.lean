/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Total
public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Basic
public import QPainleve.CategoryTheory.Monoidal.Reindex

/-!
# Monoidal diagrams of all weight lines of a torsor

The total category includes arrows that change both the scheme and the
torsor. The map on each weight is an isomorphism to a pullback.
-/

public noncomputable section

open CategoryTheory Multiplicative
open CategoryTheory.Pseudofunctor.CoGrothendieck

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [AddMonoid M]
    (χ : WeightEvaluation G (Multiplicative M)) (hJ : J ≤ fpqcTopology)
    (hZ : zariskiTopology ≤ J)

local notation "T" => Sheaf.torsorPseudofunctor G

/-- All characters together, as a weight diagram over the schemes
underlying the total category of torsors. -/
@[expose]
def weightDiagram :
    WeightDiagram (Pseudofunctor.CoGrothendieck.forget T ⋙ Over.forget S) M where
  weight X := (χ.weights hJ hZ X.fiber).onAdditiveWeights
  lax X := by
    exact (inferInstance : (χ.weights hJ hZ X.fiber).onAdditiveWeights.LaxMonoidal)
  map f := (Functor.onAdditiveWeightsIso (χ.weightsMap hJ hZ f.base f.fiber)).hom
  monoidal f := by
    exact inferInstanceAs (NatTrans.IsMonoidal
      (Functor.onAdditiveWeightsIso (χ.weightsMap hJ hZ f.base f.fiber)).hom)
  map_id X m := by
    erw [Functor.onAdditiveWeightsIso_hom_app]
    have h := χ.weightsMap_id hJ hZ X.fiber (.mk (ofAdd m))
    exact (congrArg (fun z ↦ (χ.weightsMap hJ hZ (𝟙 X.base)
      ((Sheaf.Torsor.overMapPullbackId G X.base).inv.app X.fiber)).hom.app (.mk (ofAdd m)) ≫ z)
      (Category.id_comp _)).trans h
  map_comp f g m := by
    erw [Functor.onAdditiveWeightsIso_hom_app, Functor.onAdditiveWeightsIso_hom_app,
      Functor.onAdditiveWeightsIso_hom_app]
    have h := χ.weightsMap_comp hJ hZ g.base g.fiber f.base f.fiber (.mk (ofAdd m))
    change _ ≫ 𝟙 _ ≫ (pullbackComp f.base.left g.base.left).inv.app _ = _
    rw [Category.id_comp]
    refine (Iso.comp_inv_eq ((pullbackComp f.base.left g.base.left).app _)).mpr ?_
    exact h.trans (Category.assoc _ _ _).symm

variable {X Y : ∫ᶜ (Sheaf.torsorPseudofunctor G)} (f : X ⟶ Y)

@[simp] theorem weightDiagram_weight (X : ∫ᶜ T) :
    (χ.weightDiagram hJ hZ).weight X = (χ.weights hJ hZ X.fiber).onAdditiveWeights := by rfl

@[simp] theorem weightDiagram_map :
    (χ.weightDiagram hJ hZ).map (X := X) (Y := Y) f =
      (Functor.onAdditiveWeightsIso (χ.weightsMap hJ hZ (P := Y.fiber) (Q := X.fiber)
        f.base f.fiber)).hom := by rfl

instance : IsIso ((χ.weightDiagram hJ hZ).map f) := by
  let e := χ.weightsMap hJ hZ (P := Y.fiber) (Q := X.fiber) f.base f.fiber
  exact (inferInstance : IsIso (Functor.onAdditiveWeightsIso e).hom)

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
