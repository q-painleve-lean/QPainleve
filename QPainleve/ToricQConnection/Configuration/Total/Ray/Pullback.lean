/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Total.Module
public import QPainleve.ToricQConnection.Configuration.Total.Ray.Basic
import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Descent

/-! # Base change and detection with different reference labels -/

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

local notation "E" => rayEvaluation k o v d roots
local notation "𝒞" => boundarySection k o v d roots
local notation "𝒜" => integralAlgebra k o v d roots
local notation "𝓑 " Z:arg =>
  @Mon.X (Scheme.Modules (Over.left (Pseudofunctor.CoGrothendieck.base Z)))
    Modules.instCategory (instMonoidalCategory (Over.left (Pseudofunctor.CoGrothendieck.base Z)))
    (Pseudofunctor.MonoidFamily.obj 𝒜 (LocallyDiscrete.mk (Opposite.op Z)))
local notation "R" => CategoryTheory.Pseudofunctor.MonoidFamily.reindex 𝒜

variable (f : X ⟶ Y)

/-- Compute a pulled flag with a possibly different reference label over
the new base. The flag in this equivalence is already on the new base. -/
theorem isScalarFlag_reindex_iff
    (W : CategoryTheory.Mod Y.base.left.Modules (𝓑 Y))
    {w : N} {i a : I} (hi : v i = w) (ha : v a = w)
    {n : ℕ} (b : Fin n → I) (hb : ∀ l, v (b l) = w) (r : Fin n → ℕ)
    (U' V' : Subobject ((pullback f.base.left).obj W.X))
    (P' : Fin (n + 1) → Subobject ((pullback f.base.left).obj W.X)) :
    IsScalarFlag (Action.operator (A := 𝓑 X) ((R f.op.toLoc).obj W) (𝒞 X a))
      (fun l ↦ ↑(relativeUnit (E X.fiber w a ha) (E X.fiber w (b l) (hb l)))) r U' V' P' ↔
    IsScalarFlag ((pullback f.base.left).map (Action.operator W (𝒞 Y i)))
      (fun l ↦ f.base.left.appTop
        ↑(relativeUnit (E Y.fiber w i hi) (E Y.fiber w (b l) (hb l)))) r U' V' P' := by
  refine (isScalarFlag_boundarySection_iff k o v d roots X ha hi
    ((R f.op.toLoc).obj W) U' V' b hb r P').trans ?_
  erw [operator_boundarySection_reindex k o v d roots f W i]
  change _ ↔ IsScalarFlag ((pullback f.base.left).map (Action.operator W (𝒞 Y i)))
    (fun l ↦ ↑(Units.map (f.base.left.appTop.hom : Γ(Y.base.left, ⊤) →* Γ(X.base.left, ⊤))
      (relativeUnit (E Y.fiber w i hi) (E Y.fiber w (b l) (hb l))))) r U' V' P'
  simp only [rayEvaluation_ratio_map k o v d roots (f := f)]
  exact Iff.rfl

/-- Arbitrary base change with the upper inclusion retained. Only this
one injectivity hypothesis is needed to preserve all the intermediate steps. -/
theorem isScalarFlag_boundarySection_pullback
    (W : CategoryTheory.Mod Y.base.left.Modules (𝓑 Y))
    {w : N} {i a : I} (hi : v i = w) (ha : v a = w)
    {n : ℕ} (b : Fin n → I) (hb : ∀ l, v (b l) = w) (r : Fin n → ℕ)
    (U V : Subobject W.X) (P : Fin (n + 1) → Subobject W.X)
    (h : IsScalarFlag (Action.operator W (𝒞 Y i))
      (fun l ↦ ↑(relativeUnit (E Y.fiber w i hi) (E Y.fiber w (b l) (hb l)))) r U V P)
    (hv : Mono ((pullback f.base.left).map V.arrow)) :
    IsScalarFlag (Action.operator (A := 𝓑 X) ((R f.op.toLoc).obj W) (𝒞 X a))
      (fun l ↦ ↑(relativeUnit (E X.fiber w a ha) (E X.fiber w (b l) (hb l)))) r
      (pulled f.base.left U) (pulled f.base.left V) (pulled f.base.left ∘ P) :=
  (isScalarFlag_reindex_iff k o v d roots f W hi ha b hb r _ _ _).mpr
    (h.baseChange f.base.left hv)

/-- A different reference label may be used on each member of a flat fpqc
cover. Equality of center values is allowed throughout. -/
theorem isScalarFlag_boundarySection_iff_forall_reindex
    (W : CategoryTheory.Mod Y.base.left.Modules (𝓑 Y))
    {w : N} {i : I} (hi : v i = w)
    {n : ℕ} (b : Fin n → I) (hb : ∀ l, v (b l) = w) (r : Fin n → ℕ)
    (U V : Subobject W.X) (P : Fin (n + 1) → Subobject W.X)
    [W.X.IsQuasicoherent] [(U : Y.base.left.Modules).IsQuasicoherent]
    {J : Type*} {Z : J → ∫ᶜ (configurationStack k o v d roots)} (p : ∀ l, Z l ⟶ Y)
    [∀ l, Flat (p l).base.left]
    (hp : Sieve.ofArrows (fun l ↦ (Z l).base.left) (fun l ↦ (p l).base.left) ∈
      fpqcTopology Y.base.left)
    (c : J → I) (hc : ∀ l, v (c l) = w) :
    IsScalarFlag (Action.operator W (𝒞 Y i))
      (fun l ↦ ↑(relativeUnit (E Y.fiber w i hi) (E Y.fiber w (b l) (hb l)))) r U V P ↔
    ∀ l, IsScalarFlag (Action.operator (A := 𝓑 (Z l)) ((R (p l).op.toLoc).obj W) (𝒞 (Z l) (c l)))
      (fun m ↦ ↑(relativeUnit (E (Z l).fiber w (c l) (hc l)) (E (Z l).fiber w (b m) (hb m)))) r
      (pulled (p l).base.left U) (pulled (p l).base.left V) (pulled (p l).base.left ∘ P) := by
  refine (isScalarFlag_iff_forall_pulled (fun l ↦ (p l).base.left) hp _ _ _ _ _ _).trans ?_
  exact forall_congr' fun l ↦
    (isScalarFlag_reindex_iff k o v d roots (p l) W hi (hc l) b hb r _ _ _).symm

end QPainleve.ToricQConnection.configurationStack
