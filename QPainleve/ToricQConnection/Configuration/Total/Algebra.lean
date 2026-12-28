/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Diagram
public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Comparison
import TauCeti.Algebra.Group.Units.Basic
public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Integral

/-!
# Integral quantum algebras on the total category of configurations

The monoid family is indexed by actual configurations over varying schemes.
The distinguished sections are obtained from the boundary evaluations. The
only rank hypothesis is the existence of a two-element basis.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

open QPainleve.IntegralTorus Module

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology

variable {X Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)

attribute [local instance] QPainleve.IntegralTorus.dualDecidableEq

local notation "D" => weights k o v d roots
local notation "q" => normalPeriod k o v d roots
local notation "ev" => boundaryEvaluation k o v d roots
local notation "L" => weight k o v d roots

/-- The lattice of a configuration is free. -/
theorem latticeFree : Module.Free ℤ N :=
  (Module.free_def ℤ N).mpr ⟨Fin 2, inferInstance⟩

attribute [local instance] latticeFree

/-- The rank used by the integral twist. -/
theorem latticeRank : finrank ℤ N = 2 := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Basis (Fin 2) ℤ N))
  exact (finrank_eq_card_basis b).trans (Fintype.card_fin _)

/-- The integral quantum algebra of the universal torsor, twisted by the
normal period. Its algebra maps define restriction of scalars on actions. -/
abbrev integralAlgebra : Pseudofunctor.MonoidFamily (overDiagram (baseScheme k o v d roots)) :=
  (D).integralFamily o latticeRank (fun X ↦ q X.fiber)
    (fun f ↦ normalPeriod_map k o v d roots f)

local notation "A" => integralAlgebra k o v d roots
local notation "P " X:arg => Sheaf.Torsor.restrict (fppfTopology.over
  (Over.left (Pseudofunctor.CoGrothendieck.base X)))
  (Over.iteratedSliceBackward (Pseudofunctor.CoGrothendieck.base X))
  (CostructuredArrow.left (Pseudofunctor.CoGrothendieck.fiber X))

/-- The algebra at a configuration is the integral twist of its torsor. -/
theorem integralAlgebra_obj (X : ∫ᶜ (configurationStack k o v d roots)) :
    (A).obj (.mk (op X)) = (family o latticeRank ((χ).overScheme X.base) hJ hZ
      (q X.fiber)).obj (P X) := by rfl

/-- The algebra comparison is induced by the given arrow of torsors. -/
theorem integralAlgebra_map :
    (A).map f.op.toLoc =
      comparison o latticeRank χ hJ hZ f.base f.fiber.left
        (normalPeriod_map k o v d roots f) := by
  have h := map_torsorWithMapForget_fiber (configurationAction k o v d roots) f
  erw [← h, comparison_eq _ _ _ _ _ _ _ _ (fun i j ↦ by
    rw [orientedFactor_apply, orientedFactor_apply]
    exact Units.map_val_zpow (normalPeriod_map k o v d roots f) _)]
  rfl

/-- The homogeneous inclusion of a weight space. -/
abbrev inclusion (X : ∫ᶜ (configurationStack k o v d roots)) (m : Dual ℤ N) :
    ((L ⟨ofAdd m⟩).obj X).fiber ⟶ ((A).obj (.mk (op X))).X :=
  ιTwistedTotal ((D).weight X) (orientedFactor o latticeRank (q X.fiber)) m

local notation "j" => inclusion k o v d roots

/-- Compatibility of all homogeneous inclusions, including at a change of torsor. -/
@[reassoc] theorem inclusion_map (m : Dual ℤ N) :
    j X m ≫ ((A).map f.op.toLoc).hom =
      ((L ⟨ofAdd m⟩).map f).fiber ≫ (pullback f.base.left).map (j Y m) := by
  erw [integralAlgebra_map, weight_map_fiber]
  exact ι_comparison o latticeRank χ hJ hZ f.base f.fiber.left
    (normalPeriod_map k o v d roots f) m

/-- The section of the boundary summand evaluating to one. -/
def boundarySection (X : ∫ᶜ (configurationStack k o v d roots)) (i : I) :
    𝟙_ X.base.left.Modules ⟶ ((A).obj (.mk (op X))).X :=
  normalized o latticeRank ((χ).overScheme X.base) hJ hZ (q X.fiber)
    (P X) (o.intersectionForm (v i)) (ev X.fiber i)

local notation "C" => boundarySection k o v d roots

/-- Expression of the normalized section inside the direct sum. -/
theorem boundarySection_eq (X : ∫ᶜ (configurationStack k o v d roots)) (i : I) :
    C X i = (ev X.fiber i).inv ≫ j X (o.intersectionForm (v i)) := by
  unfold boundarySection
  erw [normalized_def]
  rfl

/-- The normalized sections commute with all configuration arrows. -/
@[reassoc] theorem boundarySection_map (i : I) :
    C X i ≫ ((A).map f.op.toLoc).hom =
      Functor.LaxMonoidal.ε (pullback f.base.left) ≫ (pullback f.base.left).map (C Y i) := by
  erw [boundarySection_eq, boundarySection_eq, Category.assoc, inclusion_map,
    ← Category.assoc, boundaryEvaluation_inv_weight_map, Category.assoc, Functor.map_comp]
  rfl

end QPainleve.ToricQConnection.configurationStack
