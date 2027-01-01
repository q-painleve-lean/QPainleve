/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Semilinear.Equiv
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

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

local notation "φ" => (σ : A →+* A)
local notation "ψ" => (τ : B →+* B)

/-- Package an operator on a module over the coefficients as an
equivalence semilinear for the larger algebra. -/
private def asSemilinear : M ≃ₛₗ[φ] M :=
  { AddEquivClass.toAddEquiv F with map_smul' := hF }

private def extended : N ≃ₛₗ[ψ] N :=
  hi.semilinearEquiv hi (σ := φ) (τ := ψ) h (asSemilinear hF)

/-- Scalar extension in the coefficient-linear presentation. -/
def semilinearOperator : N ≃ₗ[S] N :=
  { (hi.extended h hF).toAddEquiv with
    map_smul' := (hi.extended h hF).toLinearMap.map_smulₛₗ_of_tower_of_map_algebraMap
      (τ := RingHom.id S) hτ }

/-- Semilinearity is preserved. -/
theorem semilinearOperator_smul (b : B) (x : N) :
    hi.semilinearOperator hτ h hF (b • x) = τ b • hi.semilinearOperator hτ h hF x :=
  (hi.extended h hF).map_smulₛₗ b x

@[simp] theorem semilinearOperator_apply (x : M) :
    hi.semilinearOperator hτ h hF (i x) = i (F x) := by
  exact hi.semilinearEquiv_apply hi (σ := φ) (τ := ψ) h (asSemilinear hF) x

@[simp] theorem semilinearOperator_symm_apply (x : M) :
    (hi.semilinearOperator hτ h hF).symm (i x) = i (EquivLike.inv F x) := by
  rw [LinearEquiv.symm_apply_eq, semilinearOperator_apply]
  exact congrArg i (EquivLike.right_inv F x).symm

/-- The inverse operator is semilinear for the inverse automorphism. -/
theorem semilinearOperator_symm_smul (b : B) (x : N) :
    (hi.semilinearOperator hτ h hF).symm (b • x) =
      τ.symm b • (hi.semilinearOperator hτ h hF).symm x :=
  (hi.extended h hF).symm.map_smulₛₗ b x

/-- Among semilinear operators the extension is characterized by the
intertwining condition on the original module. -/
theorem eq_semilinearOperator_iff {G : N ≃ₗ[S] N}
    (hG : ∀ b : B, ∀ y, G (b • y) = τ b • G y) :
    G = hi.semilinearOperator hτ h hF ↔ ∀ x, G (i x) = i (F x) := by
  refine ⟨fun he x ↦ by rw [he, semilinearOperator_apply], fun he ↦ ?_⟩
  have he' : asSemilinear hG = hi.extended h hF := by
    exact (hi.eq_semilinearEquiv_iff hi (σ := φ) (τ := ψ) h
      (asSemilinear hF) (asSemilinear hG)).mpr he
  have h₁ := LinearEquiv.congr_fun he'
  exact LinearEquiv.ext h₁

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
      ∀ x, j (b (F x)) = j (G (b x)) :=
  hi.comp_semilinearEquiv_eq_iff_on_generators hi (σ := φ) (τ := ψ) h (asSemilinear hF)
    hj hj (asSemilinear hG) (b := b) (c := b) hu hu

/-- A linear map becomes horizontal exactly when the two composites
agree after applying the target comparison map. This test also works
for a specialization that kills a nonzero difference. -/
theorem semiconj_lift_semilinearOperator_iff (b : M →ₗ[A] M') :
    (∀ y, hi.lift (j.comp b) (hi.semilinearOperator hτ h hF y) =
      hj.semilinearOperator hτ h hG (hi.lift (j.comp b) y)) ↔
      ∀ x, j (b (F x)) = j (G (b x)) := by
  exact hi.semiconj_semilinearOperator_iff hτ h hF hj hG (b := b) (hi.lift_eq (j.comp b))

end Maps

end IsBaseChange
