/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented

/-!
# Weight actions in a chosen origin

Each weight line is a copy of the ground ring. The twisted multiplication
rule and the unit determine a torus representation from its actions on
these lines. Intertwiners are detected on homogeneous sections.
-/

public noncomputable section

open Module TauCeti TwistedMonoidAlgebra Multiplicative

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommSemiring R] {q : Rˣ}
    {M : Type*} [AddCommMonoid M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)

/-- Action of a section of a trivialized weight line. -/
def weightAction (m : Dual ℤ N) : R →ₗ[R] Module.End R M :=
  LinearMap.toSpanSingleton R _ (ρ (of (ofAdd m)))

/-- The coordinate of the section scales the operator of its monomial. -/
theorem weightAction_eq_smul (m : Dual ℤ N) (b : R) :
    weightAction ρ m b = b • ρ (of (ofAdd m)) := by
  rw [weightAction, LinearMap.toSpanSingleton_apply]

@[simp] theorem weightAction_one (m : Dual ℤ N) :
    weightAction ρ m 1 = ρ (of (ofAdd m)) := by
  rw [weightAction_eq_smul, one_smul]

@[simp] theorem weightAction_zero (b : R) :
    weightAction ρ 0 b = b • (1 : Module.End R M) := by
  rw [weightAction_eq_smul, ofAdd_zero, of_one, map_one]

/-- Composing operators is the action of the twisted product of their sections. -/
theorem weightAction_mul (m n : Dual ℤ N) (b c : R) :
    weightAction ρ m b * weightAction ρ n c =
      weightAction ρ (m + n) (b * c * (q ^ orientedTwist o hN m n : Rˣ).val) := by
  simp only [weightAction_eq_smul, smul_mul_assoc, mul_smul_comm, ← map_mul, of_mul_of,
    map_smul, orientedFactor_apply, toAdd_ofAdd, ofAdd_add, mul_smul]
  exact smul_comm _ _ _

/-- The twisted product rule and unit suffice to recover a unique torus
representation from linear actions of the sections of each weight line. -/
theorem existsUnique_weightAction_iff (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (q : Rˣ) (a : Dual ℤ N → R →ₗ[R] Module.End R M) :
    (∃! ρ : OrientedTorus o hN q →ₐ[R] Module.End R M, weightAction ρ = a) ↔
      a 0 1 = 1 ∧ ∀ m n, a m 1 * a n 1 = a (m + n) (q ^ orientedTwist o hN m n : Rˣ).val := by
  refine ⟨?_, fun ⟨h₁, h⟩ ↦ ?_⟩
  · rintro ⟨ρ, rfl, _⟩
    exact ⟨by simp, fun m n ↦ by simpa only [one_mul] using weightAction_mul ρ m n 1 1⟩
  let ρ : OrientedTorus o hN q →ₐ[R] Module.End R M :=
    TwistedMonoidAlgebra.lift (fun m ↦ a m.toAdd 1) h₁ fun m n ↦ by
      rw [h, orientedFactor_apply, toAdd_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨ρ, ?_, ?_⟩
  · funext m
    apply LinearMap.ext_ring
    rw [weightAction_one]
    simp only [ρ, lift_of, toAdd_ofAdd]
  · intro σ hσ
    apply TwistedMonoidAlgebra.algHom_ext
    intro m
    change σ (of (ofAdd m.toAdd)) = _
    rw [← weightAction_one, hσ]
    simp only [ρ, lift_of]

/-- A linear map intertwines the full actions exactly when it
intertwines every section of every weight line. -/
theorem intertwines_iff_weightAction {M' : Type*} [AddCommMonoid M'] [Module R M']
    (σ : OrientedTorus o hN q →ₐ[R] Module.End R M') (e : M →ₗ[R] M') :
    (∀ a, Function.Semiconj e (ρ a) (σ a)) ↔
      ∀ m b, Function.Semiconj e (weightAction ρ m b) (weightAction σ m b) := by
  constructor
  · intro h m b x
    simp only [weightAction_eq_smul, LinearMap.smul_apply, map_smul, h _ x]
  · intro h a x
    have he : e ∘ₗ LinearMap.applyₗ x ∘ₗ ρ.toLinearMap =
        LinearMap.applyₗ (e x) ∘ₗ σ.toLinearMap := by
      apply (TwistedMonoidAlgebra.basis R _ (orientedFactor o hN q)).ext
      intro m
      rw [TwistedMonoidAlgebra.basis_apply]
      change e (ρ (of m) x) = σ (of m) (e x)
      simpa only [weightAction_one, ofAdd_toAdd] using h m.toAdd 1 x
    exact DFunLike.congr_fun he a

end QPainleve.IntegralTorus
