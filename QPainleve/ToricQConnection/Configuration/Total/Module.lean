/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Algebra
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic

/-! # Base change of boundary operators and intrinsic evaluations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {X Y : ∫ᶜ (configurationStack k o v d roots)}

local notation "𝒞" => boundarySection k o v d roots
local notation "𝒜" => integralAlgebra k o v d roots
local notation "𝓑" => integralAlgebraObject k o v d roots
local notation "R" => CategoryTheory.Pseudofunctor.MonoidFamily.reindex 𝒜

variable (f : X ⟶ Y)

local notation "j" => inclusion k o v d roots
local notation "L" => weight k o v d roots
local notation "E" => rayEvaluation k o v d roots

/-- The normalized boundary operator on the reindexed module. -/
@[simp] theorem operator_boundarySection_reindex
    (W : CategoryTheory.Mod Y.base.left.Modules (𝓑 Y)) (i : I) :
    Action.operator (show CategoryTheory.Mod X.base.left.Modules (𝓑 X) from
      (R f.op.toLoc).obj W) (𝒞 X i) =
      (pullback f.base.left).map (Action.operator W (𝒞 Y i)) := by
  let a := (𝒜).map f.op.toLoc
  let ha : IsMonHom (N := (pullback f.base.left).obj (𝓑 Y)) (M := 𝓑 X) a.hom :=
    a.isMonHom_hom
  exact Action.operator_baseChange f.base.left W a.hom (boundarySection_map k o v d roots f i)

/-- Reindex the entire weight-line equation, on a presentation of the new step. -/
theorem evaluationDifference_reindex {w : N} {i : I} (hi : v i = w)
    (W : CategoryTheory.Mod Y.base.left.Modules (𝓑 Y)) (U : Subobject W.X) :
    (𝟙 _ ⊗ₘ pulledEpi f.base.left U) ≫
      Action.evaluationDifference (A := 𝓑 X) ((R f.op.toLoc).obj W)
        (j X (o.intersectionForm w))
        (pulled f.base.left U) (E X.fiber w i hi).hom =
      ((L ⟨ofAdd (o.intersectionForm w)⟩).map f).fiber ▷
        (pullback f.base.left).obj (U : Y.base.left.Modules) ≫
        Functor.LaxMonoidal.μ (pullback f.base.left) _ _ ≫ (pullback f.base.left).map
          (Action.evaluationDifference W (j Y (o.intersectionForm w)) U
            (E Y.fiber w i hi).hom) := by
  let a := (𝒜).map f.op.toLoc
  let ha : IsMonHom (N := (pullback f.base.left).obj (𝓑 Y)) (M := 𝓑 X) a.hom :=
    a.isMonHom_hom
  exact Action.evaluationDifference_baseChange f.base.left W (j Y (o.intersectionForm w)) U
    a.hom _ (inclusion_map k o v d roots f _) (weight_map_rayEvaluation k o v d roots f hi)

end QPainleve.ToricQConnection.configurationStack
