/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Evaluation
public import QPainleve.ToricQConnection.Configuration.Total.Algebra

/-! # Flags on a single ray of an unpointed configuration

Every label supplies a normalized boundary section. When several labels
share the ray, use any of them to write the ordered flag equations.
The scalar of a successive factor is the ratio of its own evaluation to
that of the reference label.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (X : ∫ᶜ (configurationStack k o v d roots))

local notation "E" => rayEvaluation k o v d roots
local notation "𝒞" => boundarySection k o v d roots
local notation "j" => inclusion k o v d roots

variable {w : N} {i a : I} (hi : v i = w) (ha : v a = w)

local notation "𝒜" => integralAlgebra k o v d roots
local notation "𝓑 " Z:arg =>
  @Mon.X (Scheme.Modules (Over.left (Pseudofunctor.CoGrothendieck.base Z)))
    Modules.instCategory (instMonoidalCategory (Over.left (Pseudofunctor.CoGrothendieck.base Z)))
    (Pseudofunctor.MonoidFamily.obj 𝒜 (LocallyDiscrete.mk (Opposite.op Z)))

/-- The scalar relation for one label in a chosen normalization is precisely
the lowering equation on the entire weight line. -/
theorem boundarySection_factors_iff
    (W : CategoryTheory.Mod X.base.left.Modules (𝓑 X)) (U V : Subobject W.X) :
    V.Factors (U.arrow ≫ (Action.operator W (𝒞 X i) -
      W.X.globalSectionsSmul ↑(relativeUnit (E X.fiber w i hi) (E X.fiber w a ha)))) ↔
    V.Factors (Action.evaluationDifference W (j X (o.intersectionForm w)) U
      (E X.fiber w a ha).hom) := by
  erw [← rayEvaluation_inv_inclusion k o v d roots X hi]
  exact Action.factors_relativeUnit_iff W _ _ U V _

/-- Any two reference labels select exactly the same flags on the given
ordered list of labels, including on the collision locus. -/
theorem isScalarFlag_boundarySection_iff
    (W : CategoryTheory.Mod X.base.left.Modules (𝓑 X)) (U V : Subobject W.X)
    {n : ℕ} (b : Fin n → I)
    (hb : ∀ l, v (b l) = w) (r : Fin n → ℕ) (P : Fin (n + 1) → Subobject W.X) :
    IsScalarFlag (Action.operator W (𝒞 X i))
      (fun l ↦ ↑(relativeUnit (E X.fiber w i hi) (E X.fiber w (b l) (hb l)))) r U V P ↔
    IsScalarFlag (Action.operator W (𝒞 X a))
      (fun l ↦ ↑(relativeUnit (E X.fiber w a ha) (E X.fiber w (b l) (hb l)))) r U V P := by
  erw [← rayEvaluation_inv_inclusion k o v d roots X hi,
    ← rayEvaluation_inv_inclusion k o v d roots X ha]
  exact isScalarFlag_relativeUnit_iff W _ _ (fun l ↦ E X.fiber w (b l) (hb l)) r U V P _

end QPainleve.ToricQConnection.configurationStack
