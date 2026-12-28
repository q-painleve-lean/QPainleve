/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Morphism
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-!
# Weight lines on the category of torsors

For each weight the functor to the fibred category of modules takes every
arrow to a strongly cartesian arrow.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)

variable {X Y Z : ∫ᶜ (Sheaf.torsorPseudofunctor G)}
    (m : Discrete M)

local notation "L " X:arg =>
  Functor.obj (weights χ hJ hZ (Pseudofunctor.CoGrothendieck.fiber X)) m

-- On a total arrow the source and target of the fibre map involve the torsor
-- pseudofunctor. They reduce to the expected torsors only beyond instance transparency.
instance weightsMap_fiber_isMonoidal (f : X ⟶ Y) :
    NatTrans.IsMonoidal (χ.weightsMap hJ hZ f.base f.fiber).hom :=
  χ.weightsMap_isMonoidal hJ hZ f.base f.fiber

/-- Each weight defines a functor over schemes on the whole category of torsors. -/
-- Expose the object and base arrow so that the dependent fibre projections have
-- the stated scheme and pullback functor as their types.
@[expose, simps obj_base obj_fiber map_base map_fiber]
def totalWeight : ∫ᶜ (Sheaf.torsorPseudofunctor G) ⥤ ∫ᶜ modulesPseudofunctor.{u} where
  obj X := ⟨X.base.left, L X⟩
  map f := ⟨f.base.left, (χ.weightsMap hJ hZ f.base f.fiber).hom.app m⟩
  map_id X := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id, categoryStruct_id_fiber (F := modulesPseudofunctor),
      modulesPseudofunctor_mapId_inv_toNatTrans]
    apply (cancel_mono ((pullbackId X.base.left).hom.app (L X))).mp
    erw [Iso.inv_hom_id_app]
    exact χ.weightsMap_id hJ hZ X.fiber m
  map_comp {X Y Z} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id, categoryStruct_comp_fiber (F := modulesPseudofunctor),
      modulesPseudofunctor_mapComp_inv_toNatTrans]
    exact χ.weightsMap_comp hJ hZ g.base g.fiber f.base f.fiber m

/-- The functor lies over the scheme underlying each object of the slice. -/
theorem totalWeight_forget :
    χ.totalWeight hJ hZ m ⋙ Pseudofunctor.CoGrothendieck.forget modulesPseudofunctor =
      Pseudofunctor.CoGrothendieck.forget (Sheaf.torsorPseudofunctor G) ⋙ Over.forget S := by
  rfl

/-- All morphisms are sent to strongly cartesian arrows of the fibred category of modules. -/
instance totalWeight_isStronglyCartesian (f : X ⟶ Y) :
    Functor.IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget modulesPseudofunctor)
      f.base.left ((χ.totalWeight hJ hZ m).map f) := by
  have : IsIso ((χ.totalWeight hJ hZ m).map f).fiber :=
    inferInstanceAs (IsIso ((χ.weightsMap hJ hZ f.base f.fiber).hom.app m))
  exact isStronglyCartesian_of_isIso_fiber ((χ.totalWeight hJ hZ m).map f)

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
