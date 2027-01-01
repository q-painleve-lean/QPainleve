/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Semilinear.Equiv
public import QPainleve.Algebra.Module.Equiv.Semilinear
import TauCeti.Algebra.Module.Equiv.RestrictScalars.OfAlgEquiv

/-!
# Changing coefficients of semilinear operators

An additive equivalence acts semilinearly for a specified automorphism.
Its extension is linear over the new coefficient ring.
The target automorphism must extend the source automorphism and fix
the target coefficients.
-/

public noncomputable section

namespace IsBaseChange

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {S A B M N : Type*} [CommSemiring S]
    [CommSemiring A] [CommSemiring B] [Algebra S B] [Algebra A B]
    [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module S N] [Module B N] [IsScalarTower S B N]
    [Module A N] [IsScalarTower A B N]
    {i : M →ₗ[A] N} (hi : IsBaseChange B i)
    {σ : A ≃+* A} {τ : B ≃+* B}
    (hτ : ∀ s, τ (algebraMap S B s) = algebraMap S B s)
    (h : ∀ a, τ (algebraMap A B a) = algebraMap A B (σ a))
    {E : Type*} [EquivLike E M M] [AddEquivClass E M M] {F : E}
    (hF : ∀ a : A, ∀ x, F (a • x) = σ a • F x)

local notation "σ₀" => (σ : A →+* A)
local notation "τ₀" => (τ : B →+* B)

private def extended : N ≃ₛₗ[τ₀] N :=
  hi.semilinearEquiv hi (σ := σ₀) (τ := τ₀) h (AddEquiv.toSemilinearEquiv (σ := σ₀) F hF)

/-- Scalar extension in the coefficient-linear presentation. -/
def semilinearOperator : N ≃ₗ[S] N :=
  LinearEquiv.restrictScalarsOfAlgEquiv (φ := AlgEquiv.ofCommutes τ hτ) (hi.extended h hF)

private theorem coe_semilinearOperator :
    ⇑(hi.semilinearOperator hτ h hF) = hi.extended h hF := by
  rw [semilinearOperator, LinearEquiv.coe_restrictScalarsOfAlgEquiv]

/-- Semilinearity is preserved. -/
@[simp] theorem semilinearOperator_smul (b : B) (x : N) :
    hi.semilinearOperator hτ h hF (b • x) = τ b • hi.semilinearOperator hτ h hF x := by
  rw [coe_semilinearOperator, LinearEquiv.map_smulₛₗ]
  rfl

@[simp] theorem semilinearOperator_apply (x : M) :
    hi.semilinearOperator hτ h hF (i x) = i (F x) := by
  rw [coe_semilinearOperator, extended]
  simpa only [AddEquiv.coe_toSemilinearEquiv (σ := σ₀) F hF] using
    hi.semilinearEquiv_apply hi (σ := σ₀) (τ := τ₀) h (AddEquiv.toSemilinearEquiv (σ := σ₀) F hF) x

@[simp] theorem semilinearOperator_symm_apply (x : M) :
    (hi.semilinearOperator hτ h hF).symm (i x) = i (EquivLike.inv F x) := by
  rw [LinearEquiv.symm_apply_eq, semilinearOperator_apply]
  exact congrArg i (EquivLike.right_inv F x).symm

/-- The inverse operator is semilinear for the inverse automorphism. -/
@[simp] theorem semilinearOperator_symm_smul (b : B) (x : N) :
    (hi.semilinearOperator hτ h hF).symm (b • x) =
      τ.symm b • (hi.semilinearOperator hτ h hF).symm x := by
  rw [LinearEquiv.symm_apply_eq, semilinearOperator_smul, τ.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Among semilinear operators the extension is characterized by the
intertwining condition on the original module. -/
theorem eq_semilinearOperator_iff {G : N ≃ₗ[S] N}
    (hG : ∀ b : B, ∀ y, G (b • y) = τ b • G y) :
    G = hi.semilinearOperator hτ h hF ↔ ∀ x, G (i x) = i (F x) := by
  refine ⟨fun he x ↦ by rw [he, semilinearOperator_apply], fun he ↦ ?_⟩
  have he' : AddEquiv.toSemilinearEquiv (σ := τ₀) G hG = hi.extended h hF := by
    apply (hi.eq_semilinearEquiv_iff hi (σ := σ₀) (τ := τ₀) h
      (AddEquiv.toSemilinearEquiv (σ := σ₀) F hF)
      (AddEquiv.toSemilinearEquiv (σ := τ₀) G hG)).mpr
    simpa only [AddEquiv.coe_toSemilinearEquiv (σ := σ₀) F hF,
      AddEquiv.coe_toSemilinearEquiv (σ := τ₀) G hG] using he
  apply LinearEquiv.ext
  simpa only [coe_semilinearOperator, AddEquiv.coe_toSemilinearEquiv (σ := τ₀) G hG] using
    LinearEquiv.congr_fun he'

section Maps

variable {M' N' : Type*}
    [AddCommMonoid M'] [Module A M']
    [AddCommMonoid N'] [Module S N'] [Module B N'] [IsScalarTower S B N']
    [Module A N'] [IsScalarTower A B N']
    {j : M' →ₗ[A] N'} (hj : IsBaseChange B j)
    {E' : Type*} [EquivLike E' M' M'] [AddEquivClass E' M' M'] {G : E'}
    (hG : ∀ a : A, ∀ x, G (a • x) = σ a • G x)

/-- A target-linear map intertwines the extended operators if and only if
the composites on the source agree after comparison. The function on
the source need not be linear. -/
theorem semiconj_semilinearOperator_iff {b : M → M'} {u : N →ₗ[B] N'}
    (hu : ∀ x, u (i x) = j (b x)) :
    (∀ y, u (hi.semilinearOperator hτ h hF y) = hj.semilinearOperator hτ h hG (u y)) ↔
      ∀ x, j (b (F x)) = j (G (b x)) := by
  simpa only [coe_semilinearOperator, extended, AddEquiv.coe_toSemilinearEquiv (σ := σ₀) F hF,
    AddEquiv.coe_toSemilinearEquiv (σ := σ₀) G hG] using
    hi.comp_semilinearEquiv_eq_iff_on_generators hi (σ := σ₀) (τ := τ₀) h
      (AddEquiv.toSemilinearEquiv (σ := σ₀) F hF) hj hj
      (AddEquiv.toSemilinearEquiv (σ := σ₀) G hG) (b := b) (c := b) hu hu

end Maps

end IsBaseChange
