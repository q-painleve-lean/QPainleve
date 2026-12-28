/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Finite.FiberOrder
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Evaluation
public import QPainleve.ToricQConnection.Configuration.Total.Algebra
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Basic

/-! # The ordered equations on an unpointed configuration

Each ray carries its own enumeration of labels. The filtration is indexed
by the image of the ray map. The ordered scalar flag can be tested using
the action of the entire boundary weight line on each successive step.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder fiberSize)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "E" => rayEvaluation k o v d roots
local notation "𝒞" => boundarySection k o v d roots
local notation "𝓑" => integralAlgebraObject k o v d roots
local notation "j" => inclusion k o v d roots

variable (s : FiberOrder v) (X : ∫ᶜ (configurationStack k o v d roots))
    (a : ∀ ρ : Set.range v, {i // v i = ρ.val})

/-- The eigenvalues relative to one marked evaluation on each ray. -/
def rayScalar (ρ : Set.range v) (l : Fin (fiberSize v ρ)) : Γ(X.base.left, ⊤) :=
  ↑(relativeUnit (E X.fiber ρ.val (a ρ).val (a ρ).property)
    (E X.fiber ρ.val (s ρ l).val (s ρ l).property))

local notation "t" => rayScalar k o v d roots s

/-- The scalar is the period of the difference from the reference label.
The sign is fixed by the convention that the period is the ratio of
the new coordinate to the reference coordinate. -/
theorem rayScalar_eq_period (ρ : Set.range v) (l : Fin (fiberSize v ρ)) :
    t X a ρ l = ↑(periods k o v d roots X.fiber
      (ofAdd (QPainleve.Toric.labelDifference v
        ((a ρ).property.trans (s ρ l).property.symm)))) := by
  erw [rayScalar, rayEvaluation_ratio_eq_period k o v d roots X.fiber (a ρ).property
    (s ρ l).property]

/-- With any references, membership is equivalent to the equations
of the full boundary lines, independent of all normalizations. -/
theorem isOrdered_iff_evaluationFlag (r : I → ℕ) (Z : RayDiagram (fiberSize v) (𝓑 X)) :
    IsOrdered (A := 𝓑 X) (j X) (fun m (ρ : Set.range v) ↦ m ρ.val)
      (fun ρ ↦ 𝒞 X (a ρ).val) (t X a) (fun ρ l ↦ r (s ρ l).val) Z ↔
    Z.W.X.IsQuasicoherent ∧ ExhaustiveSteps (filtration Z) ∧
      JointlySeparated (filtration Z) ∧
      (∀ m : Module.Dual ℤ N, ∀ ρ n,
        Action.actionImage Z.W (j X m) (filtration Z ρ n) =
          filtration Z ρ (n + m ρ.val)) ∧
      ∀ ρ, IsEvaluationFlag (A := 𝓑 X) Z.W (j X (o.intersectionForm ρ.val))
        (fun l ↦ r (s ρ l).val) (filtration Z ρ 1) (filtration Z ρ 0) (flag Z ρ)
        (fun l ↦ (E X.fiber ρ.val (s ρ l).val (s ρ l).property).hom) := by
  erw [isOrdered_iff (A := 𝓑 X)]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  refine forall_congr' fun ρ ↦ ?_
  erw [← rayEvaluation_inv_inclusion k o v d roots X (a ρ).property]
  exact isScalarFlag_relativeUnit_iff_evaluationFlag Z.W _ _
    (fun l ↦ E X.fiber ρ.val (s ρ l).val (s ρ l).property) _ _ _ _

variable (b : ∀ ρ : Set.range v, {i // v i = ρ.val})

/-- The factor relating two normalized lists is the same unit that
relates the corresponding boundary operators. -/
theorem rayScalar_change (ρ : Set.range v) (l : Fin (fiberSize v ρ)) :
    t X b ρ l = t X a ρ l *
      ↑(relativeUnit (E X.fiber ρ.val (b ρ).val (b ρ).property)
        (E X.fiber ρ.val (a ρ).val (a ρ).property)) := by
  unfold rayScalar
  rw [mul_comm, ← Units.val_mul, relativeUnit_mul]

variable {X} {Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)

@[simp↓] theorem rayScalar_map (ρ : Set.range v) (l : Fin (fiberSize v ρ)) :
    f.base.left.appTop (t Y a ρ l) = t X a ρ l := by
  exact congrArg Units.val (rayEvaluation_ratio_map k o v d roots
    (a ρ).property (s ρ l).property f)

end QPainleve.ToricQConnection.configurationStack
