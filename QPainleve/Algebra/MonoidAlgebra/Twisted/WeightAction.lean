/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner

/-! # Linear actions on the homogeneous lines of a twisted monoid algebra -/

public noncomputable section

namespace TauCeti.TwistedMonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Monoid G] {α : G → G → Rˣ} [IsFactorSet α]
    {A : Type*} [Semiring A] [Algebra R A]
    (ρ : twistedMonoidAlgebra R G α →ₐ[R] A)

/-- Action of a section of a trivialized weight line. -/
def weightAction (m : G) : R →ₗ[R] A :=
  LinearMap.toSpanSingleton R _ (ρ (of m))

/-- The coordinate of the section scales the image of its monomial. -/
theorem weightAction_eq_smul (m : G) (b : R) :
    weightAction ρ m b = b • ρ (of m) := by
  rw [weightAction, LinearMap.toSpanSingleton_apply]

@[simp] theorem weightAction_one (m : G) :
    weightAction ρ m 1 = ρ (of m) := by
  rw [weightAction_eq_smul, one_smul]

@[simp] theorem weightAction_one_left (b : R) :
    weightAction ρ 1 b = b • (1 : A) := by
  rw [weightAction_eq_smul, of_one, map_one]

/-- Multiplication in the target agrees with the twisted product of sections. -/
theorem weightAction_mul (m n : G) (b c : R) :
    weightAction ρ m b * weightAction ρ n c =
      weightAction ρ (m * n) (b * c * (α m n : R)) := by
  simp only [weightAction_eq_smul, smul_mul_assoc, mul_smul_comm, ← map_mul, of_mul_of,
    map_smul, mul_smul]
  exact smul_comm _ _ _

/-- The unit and twisted product rule characterize families of linear maps
on the homogeneous lines arising from a unique algebra homomorphism. -/
theorem existsUnique_weightAction_iff (α : G → G → Rˣ) [IsFactorSet α] (a : G → R →ₗ[R] A) :
    (∃! ρ : twistedMonoidAlgebra R G α →ₐ[R] A, weightAction ρ = a) ↔
      a 1 1 = 1 ∧ ∀ m n, a m 1 * a n 1 = a (m * n) (α m n : R) := by
  refine ⟨?_, fun ⟨h₁, h⟩ ↦ ?_⟩
  · rintro ⟨ρ, rfl, _⟩
    exact ⟨by simp, fun m n ↦ by simpa only [one_mul] using weightAction_mul ρ m n 1 1⟩
  let ρ : twistedMonoidAlgebra R G α →ₐ[R] A :=
    TwistedMonoidAlgebra.lift (fun m ↦ a m 1) h₁ fun m n ↦ by
      rw [h, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨ρ, ?_, ?_⟩
  · funext m
    apply LinearMap.ext_ring
    rw [weightAction_one]
    simp only [ρ, lift_of]
  · intro σ hσ
    apply TwistedMonoidAlgebra.algHom_ext
    intro m
    rw [← weightAction_one, hσ]
    simp only [ρ, lift_of]

/-- A linear map intertwines the full actions exactly when it
intertwines every section of every weight line. -/
theorem intertwines_iff_weightAction {M M' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (ρ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M)
    (σ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M') (e : M →ₗ[R] M') :
    (∀ a, Function.Semiconj e (ρ a) (σ a)) ↔
      ∀ m b, Function.Semiconj e (weightAction ρ m b) (weightAction σ m b) := by
  constructor
  · intro h m b x
    simp only [weightAction_eq_smul, LinearMap.smul_apply, map_smul, h _ x]
  · intro h
    apply (TwistedMonoidAlgebra.semiconj_iff_of _ _ _).mpr
    intro m
    simpa only [weightAction_one] using h m 1

end TauCeti.TwistedMonoidAlgebra
