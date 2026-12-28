/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.LinearCombination.FiberOrder
public import QPainleve.ToricQConnection.Moduli.Ordered.Stable

/-! # Intrinsic equations for stable ordered modules over a configuration -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "E" => rayEvaluation k o v d roots
local notation "𝓑" => integralAlgebraObject k o v d roots
local notation "j" => inclusion k o v d roots

local notation "Ω" => configurationStack k o v d roots
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

variable [Fintype (Set.range v)]

/-- The stable groupoid is full on exactly the intrinsic conditions.
The diagonal bound uses the sums of the label ranks on each ray. -/
theorem rayDiagram_stableProperty_iff
    (a : (∫ᶜ Ω) → ∀ ρ : Set.range v, {i // v i = ρ.val}) (X : ∫ᶜ Ω)
    (Z : RayDiagram (fun ρ : Set.range v ↦ occCount v ρ.val) (𝓑 X)) :
    ((D a).stableProperty (wt) (rk)).prop ⟨op X⟩ Z ↔
    (Z.W.X.IsQuasicoherent ∧ ExhaustiveSteps (filtration Z) ∧
      JointlySeparated (filtration Z) ∧
      (∀ m : Module.Dual ℤ N, ∀ ρ n,
        Action.actionImage Z.W (j X m) (filtration Z ρ n) =
          filtration Z ρ (n + m ρ.val)) ∧
      ∀ ρ, IsEvaluationFlag («A» := 𝓑 X) Z.W (j X (o.intersectionForm ρ.val))
        (fun l ↦ r (s ρ l).val) (filtration Z ρ 1) (filtration Z ρ 0) (flag Z ρ)
        (fun l ↦ (E X.fiber ρ.val (s ρ l).val (s ρ l).property).hom)) ∧
    HasLocalDiagonalIndex (filtration Z) (s.multiplicity r) 1 ∧
    GeometricallyIndexStable Z.W (fun ρ ↦ filtration Z ρ 0) := by
  erw [OrderedDiagram.stableProperty_iff, isStableOrdered_iff,
    isOrdered_iff_evaluationFlag k o v d roots s a X r Z]
  have hm : s.multiplicity r = fun ρ ↦ ∑ l, r (s ρ l).val :=
    funext (s.multiplicity_def r)
  rw [hm]
  rfl

end QPainleve.ToricQConnection.configurationStack
