/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Localization.Away.LatticeOrder
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.Algebra.Module.Projective
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Projective
import TauCeti.Algebra.Module.Submodule.Pointwise
import QPainleve.LinearAlgebra.Quotient.Subquotient.Reduction.Projective

/-!
# Projective principal parts over a localization

A lattice spanning after inversion of one element gives an exhaustive
filtration. If the first quotient is projective over the coefficients,
the whole principal-parts module is projective, even without finite
generation or adic separatedness.
-/

public section

open scoped Pointwise
open Module

namespace Submodule

variable {B K M : Type*} [CommRing B] [CommRing K] [Algebra B K]
    [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower B K M]
    {r : B} {P : Submodule B M} {R : Type*} [Ring R] [SMul R B] [Module R M] [IsScalarTower R B M]

/-- Projectivity over the coefficient ring of a single grade suffices
for projectivity of the principal parts of any spanning lattice. -/
theorem projective_quotient_of_span_eq_top [IsLocalization.Away r K]
    (hp : span K (P : Set M) = ⊤) [Projective R (P.Subquotient (r • P))] :
    Projective R (M ⧸ P.restrictScalars R) := by
  let z := (IsLocalization.Away.algebraMap_isUnit (S := K) r).unit
  have hz : (z : K) = algebraMap B K r := rfl
  let F (i : ℤ) := (z ^ i • P).restrictScalars R
  have he (i : ℤ) : z ^ (i + 1) • P = z ^ i • (r • P) := by
    rw [zpow_add_one, mul_smul, units_smul_eq_smul_of_val_eq hz]
  have ha : Antitone F := fun _ _ hij ↦
    restrictScalars_mono R (zpow_smul_le_zpow_smul hz hij P)
  have hex : ⨆ i, F i = ⊤ := by
    unfold F
    rw [← restrictScalars_iSup, iSup_zpow_smul_eq_top_of_span_eq_top hz hp,
      restrictScalars_top]
  have h₀ : F 0 = P.restrictScalars R := by simp [F]
  rw [← h₀]
  apply projective_quotient_of_projective_grades ha hex
  intro i _
  let e := (LinearEquiv.smulOfUnit (M := M) (z ^ i)).restrictScalars B
  have e₁ : P.map e.toLinearMap = z ^ i • P := rfl
  have e₂ : (r • P).map e.toLinearMap = z ^ (i + 1) • P := (he i).symm
  let E := (Subquotient.congr e e₁ e₂).restrictScalars R
  let E' : (F i).Subquotient (F (i + 1)) ≃ₗ[R] (z ^ i • P).Subquotient (z ^ (i + 1) • P) :=
    Quotient.restrictScalarsEquiv R ((z ^ (i + 1) • P).comap (z ^ i • P).subtype)
  exact Projective.of_equiv (E.trans E'.symm)

/-- For a projective lattice it is enough to check projectivity
over the coefficients after reducing the ring itself. -/
theorem projective_quotient_of_projective_of_span_eq_top
    {A : Type*} [Ring A] [Module A B] [IsScalarTower A B B]
    [Module A M] [IsScalarTower A B M]
    [IsLocalization.Away r K] [Projective B P] [Projective A (B ⧸ Ideal.span {r})]
    (hp : span K (P : Set M) = ⊤) : Projective A (M ⧸ P.restrictScalars A) := by
  have h := P.projective_subquotient_smul (R := A) (Ideal.span {r})
  rw [ideal_span_singleton_smul] at h
  exact projective_quotient_of_span_eq_top (r := r) hp

end Submodule
