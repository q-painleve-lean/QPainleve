/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Weight
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Diagram
public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Precomp

/-!
# Multiplicative weight lines of configurations

Forgetting the center map gives the diagram of weight lines, with cartesian
maps for arrows of configurations.
-/

universe u

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationAction k o v d roots
local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology
local notation "π₀" => Pseudofunctor.CoGrothendieck.map (torsorWithMapForget Ω)

variable {X Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)

/-- The scheme over which a configuration is defined. -/
abbrev baseScheme : ∫ᶜ (configurationStack k o v d roots) ⥤ Scheme.{u} :=
  Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget _

/-- All the weights of the universal torsor, compatibly with multiplication. -/
@[expose] def weights : WeightDiagram (baseScheme k o v d roots) (Module.Dual ℤ N) :=
  ((χ).weightDiagram (M := Module.Dual ℤ N) hJ hZ).precomp π₀

local notation "D" => weights k o v d roots
local notation "L" => weight k o v d roots

@[simp] theorem weights_weight (X : ∫ᶜ (configurationStack k o v d roots)) :
    (D).weight X =
      ((χ).weights hJ hZ X.fiber.left).onAdditiveWeights (M := Module.Dual ℤ N) := by rfl

/-- Each component is the cartesian map of individual weight lines. -/
@[simp] theorem weights_map_app (m : Discrete (Module.Dual ℤ N)) :
    ((D).map f).app m = ((L ⟨ofAdd m.as⟩).map f).fiber := by
  let e := (χ).weightsMap hJ hZ ((π₀).map f).base ((π₀).map f).fiber
  exact Functor.onAdditiveWeightsIso_hom_app (M := Module.Dual ℤ N) e m

instance : IsIso ((D).map f) := by
  exact (inferInstance : IsIso (((χ).weightDiagram (M := Module.Dual ℤ N) hJ hZ).map ((π₀).map f)))

/-- The transition on each weight line is an isomorphism, also when
the configuration arrow changes the torsor. -/
theorem isIso_weight_map_fiber (m : Module.Dual ℤ N) :
    IsIso (((L ⟨ofAdd m⟩).map f).fiber) := by
  have h := weights_map_app k o v d roots f ⟨m⟩
  exact h ▸ (inferInstance : IsIso (((D).map f).app ⟨m⟩))

end QPainleve.ToricQConnection.configurationStack
