/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
public import QPainleve.Algebra.MonoidAlgebra.Twisted.WeightAction

/-!
# Weight actions in a chosen origin

Each weight line is a copy of the ground ring. The twisted multiplication
rule and the unit determine a torus representation from its actions on
these lines. Intertwiners are detected on homogeneous sections.
-/

public noncomputable section

open Module TauCeti Multiplicative
open TwistedMonoidAlgebra (of)

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommSemiring R] {q : Rˣ}
    {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A)

/-- Action of a section of a trivialized weight line. -/
def weightAction (m : Dual ℤ N) : R →ₗ[R] A :=
  TwistedMonoidAlgebra.weightAction ρ (ofAdd m)

/-- The oriented weight action is the one for the underlying twisted monoid algebra. -/
theorem weightAction_def (m : Dual ℤ N) :
    weightAction ρ m = TwistedMonoidAlgebra.weightAction ρ (ofAdd m) := by rfl

/-- The coordinate of the section scales the image of its monomial. -/
theorem weightAction_eq_smul (m : Dual ℤ N) (b : R) :
    weightAction ρ m b = b • ρ (of (ofAdd m)) := by
  exact TwistedMonoidAlgebra.weightAction_eq_smul _ _ _

@[simp] theorem weightAction_one (m : Dual ℤ N) :
    weightAction ρ m 1 = ρ (of (ofAdd m)) := by
  rw [weightAction_eq_smul, one_smul]

@[simp] theorem weightAction_zero (b : R) :
    weightAction ρ 0 b = b • (1 : A) := by
  exact TwistedMonoidAlgebra.weightAction_one_left ρ b

/-- Multiplication in the target agrees with the twisted product of sections. -/
theorem weightAction_mul (m n : Dual ℤ N) (b c : R) :
    weightAction ρ m b * weightAction ρ n c =
      weightAction ρ (m + n) (b * c * (q ^ orientedTwist o hN m n : Rˣ).val) := by
  simpa only [weightAction, orientedFactor_apply, toAdd_ofAdd, ofAdd_add] using
    TwistedMonoidAlgebra.weightAction_mul ρ (ofAdd m) (ofAdd n) b c

/-- The twisted product rule and unit suffice to recover a unique torus
representation from linear actions of the sections of each weight line. -/
theorem existsUnique_weightAction_iff (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (q : Rˣ) (a : Dual ℤ N → R →ₗ[R] A) :
    (∃! ρ : OrientedTorus o hN q →ₐ[R] A, weightAction ρ = a) ↔
      a 0 1 = 1 ∧ ∀ m n, a m 1 * a n 1 = a (m + n) (q ^ orientedTwist o hN m n : Rˣ).val := by
  have h := TwistedMonoidAlgebra.existsUnique_weightAction_iff (orientedFactor o hN q)
    (fun m ↦ a m.toAdd)
  simp only [orientedFactor_apply] at h
  exact h

/-- A linear map intertwines the full actions exactly when it
intertwines every section of every weight line. -/
theorem intertwines_iff_weightAction {M M' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)
    (σ : OrientedTorus o hN q →ₐ[R] Module.End R M') (e : M →ₗ[R] M') :
    (∀ a, Function.Semiconj e (ρ a) (σ a)) ↔
      ∀ m b, Function.Semiconj e (weightAction ρ m b) (weightAction σ m b) := by
  exact TwistedMonoidAlgebra.intertwines_iff_weightAction ρ σ e

end QPainleve.IntegralTorus
