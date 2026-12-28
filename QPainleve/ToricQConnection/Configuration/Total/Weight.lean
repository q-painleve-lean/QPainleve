/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Pullback
public import QPainleve.CategoryTheory.Sites.Torsor.EquivariantMaps
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Total
public import QPainleve.ToricQConnection.Configuration.Period

/-!
# Weight lines and period characters on the total category of configurations

The weight attached to a boundary label comes with a trivialization.
The normalized section and the period character are compatible with
every arrow over a change of base.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

open TauCeti.AlgebraicGeometry.Descent

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationAction k o v d roots
local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "β" => fun i ↦ ofAdd (o.intersectionForm (v i))
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology

local notation "π₀" => Pseudofunctor.CoGrothendieck.map (torsorWithMapForget Ω)

variable {X Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)
    (m : Discrete (Multiplicative (Module.Dual ℤ N)))

/-- The weight line at each configuration as a functor over schemes. -/
abbrev weight : ∫ᶜ (configurationStack k o v d roots) ⥤ ∫ᶜ modulesPseudofunctor.{u} :=
  π₀ ⋙ (χ).totalWeight hJ hZ m

local notation "L" => weight k o v d roots
local notation "ev" => boundaryEvaluation k o v d roots

/-- The underlying sheaf is the specified weight line on the original torsor. -/
@[simp↓] theorem weight_obj_fiber (X : ∫ᶜ (configurationStack k o v d roots)) :
    ((L m).obj X).fiber = ((χ).weights hJ hZ X.fiber.left).obj m := rfl

/-- Each arrow acts by the monoidal comparison induced by the torsor map. -/
@[simp↓] theorem weight_map_fiber :
    ((L m).map f).fiber =
      ((χ).weightsMap hJ hZ f.base f.fiber.left).hom.app m := by
  have h := (χ).totalWeight_map_fiber hJ hZ m ((π₀).map f)
  erw [map_torsorWithMapForget_fiber] at h
  exact h

/-- Every morphism is taken to a strongly cartesian arrow of modules. -/
theorem weight_isStronglyCartesian :
    Functor.IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget modulesPseudofunctor)
      f.base.left ((L m).map f) :=
  (χ).totalWeight_isStronglyCartesian hJ hZ m ((π₀).map f)

include f in
/-- Period characters are compatible with the map on global units. -/
theorem periods_map :
    periods k o v d roots X.fiber =
      (Units.map f.base.left.appTop.hom.toMonoidHom).comp (periods k o v d roots Y.fiber) :=
  (periods_eq_of_hom k o v d roots f.fiber).trans
    (periods_overMapPullback k o v d roots Y.fiber f.base)

/-- Boundary evaluations trivialize the corresponding weight functors compatibly
with all pullbacks. -/
@[reassoc] theorem weight_map_boundaryEvaluation (i : I) :
    ((L (.mk ((β) i))).map f).fiber ≫
      (pullback f.base.left).map (ev Y.fiber i).hom =
      (ev X.fiber i).hom ≫ Functor.LaxMonoidal.ε (pullback f.base.left) := by
  erw [weight_map_fiber, WeightEvaluation.weightsMap_hom_app, Category.assoc]
  exact (pullback_boundaryEvaluation_iff k o v d roots Y.fiber f.base X.fiber f.fiber.left).mpr
    (TorsorWithMap.left_hom_comp_hom_hom f.fiber) i

/-- The normalized boundary section pulls back to the normalized boundary section. -/
@[reassoc] theorem boundaryEvaluation_inv_weight_map (i : I) :
    (ev X.fiber i).inv ≫ ((L (.mk ((β) i))).map f).fiber =
      Functor.LaxMonoidal.ε (pullback f.base.left) ≫
        (pullback f.base.left).map (ev Y.fiber i).inv := by
  erw [weight_map_fiber, WeightEvaluation.weightsMap_hom_app, ← Category.assoc,
    boundaryEvaluation_inv_transport k o v d roots f.fiber i]
  exact boundaryEvaluation_inv_weightPullbackIso k o v d roots Y.fiber f.base i

end QPainleve.ToricQConnection.configurationStack
