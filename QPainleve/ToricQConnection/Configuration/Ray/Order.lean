/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Finite.FiberOrder
public import QPainleve.ToricQConnection.Configuration.Ray.Evaluation

/-! # Relative scalars on marked rays

Changing the reference multiplies every scalar on a ray by the same evaluation ratio.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "E" => rayEvaluation k o v d roots

variable (s : FiberOrder v) (X : ∫ᶜ (configurationStack k o v d roots))
    (a : ∀ ρ : Set.range v, {i // v i = ρ.val})

/-- The eigenvalues relative to one marked evaluation on each ray. -/
def rayScalar (ρ : Set.range v) (l : Fin (occCount v ρ.val)) : Γ(X.base.left, ⊤) :=
  ↑(relativeUnit (E X.fiber ρ.val (a ρ).val (a ρ).property)
    (E X.fiber ρ.val (s ρ l).val (s ρ l).property))

local notation "t" => rayScalar k o v d roots s

/-- The eigenvalue is the ratio of the label evaluation to the chosen reference. -/
theorem rayScalar_eq_relativeUnit (ρ : Set.range v) (l : Fin (occCount v ρ.val)) :
    t X a ρ l = ↑(relativeUnit (E X.fiber ρ.val (a ρ).val (a ρ).property)
      (E X.fiber ρ.val (s ρ l).val (s ρ l).property)) := by rfl

/-- The scalar is the period of the difference from the reference label.
The sign is fixed by the convention that the period is the ratio of
the new coordinate to the reference coordinate. -/
theorem rayScalar_eq_period (ρ : Set.range v) (l : Fin (occCount v ρ.val)) :
    t X a ρ l = ↑(periods k o v d roots X.fiber
      (ofAdd (QPainleve.Toric.labelDifference v
        ((a ρ).property.trans (s ρ l).property.symm)))) := by
  erw [rayScalar_eq_relativeUnit, rayEvaluation_ratio_eq_period k o v d roots X.fiber (a ρ).property
    (s ρ l).property]

variable (b : ∀ ρ : Set.range v, {i // v i = ρ.val})

/-- The factor relating two normalized lists is the same unit that
relates the corresponding boundary operators. -/
theorem rayScalar_change (ρ : Set.range v) (l : Fin (occCount v ρ.val)) :
    t X b ρ l = t X a ρ l *
      ↑(relativeUnit (E X.fiber ρ.val (b ρ).val (b ρ).property)
        (E X.fiber ρ.val (a ρ).val (a ρ).property)) := by
  rw [rayScalar_eq_relativeUnit, rayScalar_eq_relativeUnit, mul_comm,
    ← Units.val_mul, relativeUnit_mul]

variable {X} {Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y)

@[simp↓] theorem rayScalar_map (ρ : Set.range v) (l : Fin (occCount v ρ.val)) :
    f.base.left.appTop (t Y a ρ l) = t X a ρ l := by
  exact congrArg Units.val (rayEvaluation_ratio_map k o v d roots
    (a ρ).property (s ρ l).property f)

end QPainleve.ToricQConnection.configurationStack
