/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Diagram
public import QPainleve.ToricQConnection.Configuration.Ray.Evaluation
public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Comparison
import TauCeti.Algebra.Group.Units.Basic
public import QPainleve.AlgebraicGeometry.Modules.Twist.Family.Integral
public import TauCeti.LinearAlgebra.Basis.Fin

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

local notation "bN" => Nonempty.some (inferInstance : Nonempty (Module.Basis (Fin 2) ℤ N))
local instance : Module.Free ℤ N := Module.Free.of_basis bN
local notation "hRank" => Module.Basis.finrank_eq_of_fin bN

/-- The integral quantum algebra of the universal torsor, twisted by the
normal period. Its algebra maps define restriction of scalars on actions. -/
abbrev integralAlgebra : Pseudofunctor.MonoidFamily (overDiagram (baseScheme k o v d roots)) :=
  (D).integralFamily o hRank (fun X ↦ q X.fiber)
    (fun f ↦ normalPeriod_map k o v d roots f)

local notation "A" => integralAlgebra k o v d roots

/-- The underlying sheaf of the family algebra, in the module category of the base scheme. -/
abbrev integralAlgebraObject (X : ∫ᶜ (configurationStack k o v d roots)) :
    X.base.left.Modules := ((A).obj (.mk (op X))).X

/-- The family algebra acts in the module category of the underlying scheme. -/
scoped instance integralAlgebraMonObj (X : ∫ᶜ (configurationStack k o v d roots)) :
    MonObj (integralAlgebraObject k o v d roots X) :=
  ((A).obj (.mk (op X))).mon

local notation "P " X:arg => Sheaf.Torsor.restrict (fppfTopology.over
  (Over.left (Pseudofunctor.CoGrothendieck.base X)))
  (Over.iteratedSliceBackward (Pseudofunctor.CoGrothendieck.base X))
  (CostructuredArrow.left (Pseudofunctor.CoGrothendieck.fiber X))

/-- The algebra at a configuration is the integral twist of its torsor. -/
theorem integralAlgebra_obj (X : ∫ᶜ (configurationStack k o v d roots)) :
    (A).obj (.mk (op X)) = (family o hRank ((χ).overScheme X.base) hJ hZ
      (q X.fiber)).obj (P X) := by rfl

/-- The algebra comparison is induced by the given arrow of torsors. -/
theorem integralAlgebra_map :
    (A).map f.op.toLoc =
      comparison o hRank χ hJ hZ f.base f.fiber.left
        (normalPeriod_map k o v d roots f) := by
  have h := map_torsorWithMapForget_fiber (configurationAction k o v d roots) f
  erw [← h, comparison_eq _ _ _ _ _ _ _ _ (fun i j ↦ by
    rw [orientedFactor_apply, orientedFactor_apply]
    exact Units.map_val_zpow (normalPeriod_map k o v d roots f) _)]
  rfl

/-- Algebra comparisons over all arrows of configurations are invertible. -/
instance integralAlgebra_map_isIso : IsIso (algebraAtMap A f) := by
  change IsIso ((A).map f.op.toLoc)
  infer_instance

/-- The homogeneous inclusion of a weight space. -/
abbrev inclusion (X : ∫ᶜ (configurationStack k o v d roots)) (m : Dual ℤ N) :
    ((L ⟨ofAdd m⟩).obj X).fiber ⟶ ((A).obj (.mk (op X))).X :=
  ιTwistedTotal ((D).weight X) (orientedFactor o hRank (q X.fiber)) m

local notation "j" => inclusion k o v d roots

/-- Compatibility of all homogeneous inclusions, including at a change of torsor. -/
@[reassoc (attr := simp↓)] theorem inclusion_map (m : Dual ℤ N) :
    j X m ≫ ((A).map f.op.toLoc).hom =
      ((L ⟨ofAdd m⟩).map f).fiber ≫ (pullback f.base.left).map (j Y m) := by
  erw [integralAlgebra_map, weight_map_fiber]
  exact ι_comparison o hRank χ hJ hZ f.base f.fiber.left
    (normalPeriod_map k o v d roots f) m

/-- The section of the boundary summand evaluating to one. -/
def boundarySection (X : ∫ᶜ (configurationStack k o v d roots)) (i : I) :
    𝟙_ X.base.left.Modules ⟶ ((A).obj (.mk (op X))).X :=
  normalized o hRank ((χ).overScheme X.base) hJ hZ (q X.fiber)
    (P X) (o.intersectionForm (v i)) (ev X.fiber i)

local notation "C" => boundarySection k o v d roots

/-- Expression of the normalized section inside the direct sum. -/
theorem boundarySection_eq (X : ∫ᶜ (configurationStack k o v d roots)) (i : I) :
    C X i = (ev X.fiber i).inv ≫ j X (o.intersectionForm (v i)) := by
  unfold boundarySection
  erw [normalized_def]
  rfl

/-- The normalized sections commute with all configuration arrows. -/
@[reassoc (attr := simp↓)] theorem boundarySection_map (i : I) :
    C X i ≫ ((A).map f.op.toLoc).hom =
      Functor.LaxMonoidal.ε (pullback f.base.left) ≫ (pullback f.base.left).map (C Y i) := by
  erw [boundarySection_eq, boundarySection_eq, Category.assoc, inclusion_map,
    ← Category.assoc, boundaryEvaluation_inv_weight_map, Category.assoc, Functor.map_comp]
  rfl

/-- A normalized section is a split inclusion into the weight sum. -/
theorem boundarySection_isSplitMono (X : ∫ᶜ (configurationStack k o v d roots))
    (a : I) : IsSplitMono (C X a) := by
  rw [boundarySection_eq]
  have H (B D₀ : X.base.left.Modules) (e : B ≅ 𝟙_ X.base.left.Modules)
      (g : B ⟶ D₀) (hg : IsSplitMono g) : IsSplitMono (e.inv ≫ g) := by infer_instance
  exact H _ _ (boundaryEvaluation k o v d roots X.fiber a) (j X (o.intersectionForm (v a)))
    (Limits.isSplitMono_sigma_ι («C» := X.base.left.Modules) _ _)

local notation "E" => rayEvaluation k o v d roots

/-- Trivializations on the common weight line of a ray commute with reindexing. -/
@[reassoc] theorem weight_map_rayEvaluation {w : N} {i : I} (hi : v i = w) :
    ((L ⟨ofAdd (o.intersectionForm w)⟩).map f).fiber ≫
      (pullback f.base.left).map (E Y.fiber w i hi).hom =
      (E X.fiber w i hi).hom ≫ Functor.LaxMonoidal.ε (pullback f.base.left) := by
  subst w
  erw [rayEvaluation_rfl, rayEvaluation_rfl]
  exact weight_map_boundaryEvaluation k o v d roots f i

section

variable (X : ∫ᶜ (configurationStack k o v d roots))
variable {w : N} {i a : I} (hi : v i = w) (ha : v a = w)

/-- Write a labeled section using the common weight line of its ray. -/
theorem rayEvaluation_inv_inclusion :
    (E X.fiber w i hi).inv ≫ j X (o.intersectionForm w) = C X i := by
  subst w
  erw [rayEvaluation_rfl]
  exact (boundarySection_eq k o v d roots X i).symm

/-- Each reference section is the section of a second label multiplied
by the ratio of the second center to the first. -/
theorem boundarySection_eq_ratio :
    C X i =
      globalSectionsSmul _ ↑(relativeUnit (E X.fiber w i hi) (E X.fiber w a ha)) ≫ C X a := by
  erw [← rayEvaluation_inv_inclusion k o v d roots X hi,
    ← rayEvaluation_inv_inclusion k o v d roots X ha,
    globalSectionsSmul_relativeUnit_comp_inv_assoc]

/-- Test proportionality over the base before passing to any residue field. -/
theorem boundarySection_eq_smul_iff
    (r : Γ(X.base.left, ⊤)) :
    C X i = globalSectionsSmul _ r ≫ C X a ↔
      (relativeUnit (E X.fiber w i hi) (E X.fiber w a ha) : Γ(X.base.left, ⊤)) = r := by
  have H (Z : X.base.left.Modules) (s : 𝟙_ X.base.left.Modules ⟶ Z)
      (hs : IsSplitMono s) : Mono s := by infer_instance
  have hm : Mono (C X a) := H _ _ (boundarySection_isSplitMono k o v d roots X a)
  erw [boundarySection_eq_ratio k o v d roots X hi ha, cancel_mono (C X a)]
  exact (globalSectionsSmul_injective (𝟙_ X.base.left.Modules)).eq_iff

/-- Two sections on one ray coincide precisely when their evaluations agree. -/
theorem boundarySection_eq_iff :
    C X i = C X a ↔ E X.fiber w i hi = E X.fiber w a ha := by
  have H := boundarySection_eq_smul_iff k o v d roots X hi ha 1
  erw [globalSectionsSmul_one, Category.id_comp, Units.val_eq_one, relativeUnit_eq_one_iff] at H
  exact H

end

end QPainleve.ToricQConnection.configurationStack
