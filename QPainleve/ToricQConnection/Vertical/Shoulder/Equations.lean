/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Equations.Subquotient
import QPainleve.ToricQConnection.Vertical.Shoulder.Basic

/-!
# Equations on the two initial grades for the lifted vertical flags

The equations on the finite grades test the actual intermediate
submodules on either side of the valley. For a flag with a nonzero step, only the
shoulder numerator has to stay embedded on the test algebra. The initial negative grade
carries the values multiplied by the translation parameter.
-/

public section

open Submodule Module.End

namespace QPainleve.ToricQConnection

variable {R M S : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S] [Algebra R S]
    {n : ℕ} {P₀ P₁ Qm Q₀ Q₁ : Submodule R M} {X : Module.End R M}
    {d : Fin n → ℕ} {b : Fin n → R}

/-- The equations on the positive grade test the stages obtained by
intersecting its representatives with the opposite step. -/
theorem scalarFlagIdeal_le_ker_iff_positiveShoulder
    (hP : P₁ ≤ P₀) (hs : P₀ ≤ P₁ ⊔ Q₀)
    (h₀ : P₀ ≤ P₀.comap X) (h₁ : P₁ ≤ P₁.comap X)
    (hH : P₀ ⊓ Q₀ ≤ (P₀ ⊓ Q₀).comap X) (c : Fin n → R)
    {A : Fin (n + 1) → Submodule R (P₀.Subquotient P₁)}
    {B : Module.End R (P₀.Subquotient P₁)} (H : IsScalarFlag B b d ⊥ ⊤ A)
    (hi : (∃ i, d i ≠ 0) → Function.Injective ((P₀ ⊓ Q₀).subtype.lTensor S)) :
    scalarFlagIdeal (Subquotient.map X h₀ h₁) c A ≤ RingHom.ker (algebraMap R S) ↔
      IsScalarFlag (X.baseChange S) (fun i ↦ algebraMap R S (c i)) d
        ((P₁ ⊓ Q₀).baseChange S) ((P₀ ⊓ Q₀).baseChange S)
        (fun j ↦ (Subquotient.intermediate P₀ P₁ (A j) ⊓ Q₀).baseChange S) := by
  let e := infSubquotientEquivOfLeSup hP hs
  have hK : P₁ ⊓ Q₀ ≤ (P₁ ⊓ Q₀).comap X :=
    fun _ hx ↦ ⟨h₁ hx.1, (hH ⟨hP hx.1, hx.2⟩).2⟩
  have he (x : P₀.Subquotient P₁) : e.symm (Subquotient.map X h₀ h₁ x) =
      (↑(1 : Rˣ) : R) • Subquotient.map X hH hK (e.symm x) := by
    apply e.injective
    rw [Units.val_one, one_smul, LinearEquiv.apply_symm_apply]
    rw [infSubquotientEquivOfLeSup_map hP hs hP hs X h₀ h₁, LinearEquiv.apply_symm_apply]
  simpa only [e, Units.val_one, one_mul, ← comap_equiv_eq_map_symm,
    Subquotient.intermediate_comap_infSubquotientEquivOfLeSup] using
    Module.End.scalarFlagIdeal_le_ker_iff_isScalarFlag_intermediate_map X hH hK c hi
      (inf_le_inf_right Q₀ hP) e.symm (U := Subquotient.map X h₀ h₁) (q := 1)
      (fun _ x _ ↦ he x) H

/-- On the negative grade use values `q ξᵢ` to test the flag of values
`ξᵢ` on the translated representatives intersected with the positive step. -/
theorem scalarFlagIdeal_le_ker_iff_negativeShoulder
    (hQ : Q₀ ≤ Qm) (hs : Qm ≤ P₁ ⊔ Q₀)
    {F : M ≃ₗ[R] M} (hf : Q₀.map F.toLinearMap = Qm) (hf' : Q₁.map F.toLinearMap = Q₀)
    (h₀ : Q₀ ≤ Q₀.comap X) (hH : P₁ ⊓ Qm ≤ (P₁ ⊓ Qm).comap X)
    {q : Rˣ} (rel : ∀ x, F (X x) = (q : R) • X (F x)) (c : Fin n → R)
    {A : Fin (n + 1) → Submodule R (Q₀.Subquotient Q₁)}
    {B : Module.End R (Q₀.Subquotient Q₁)} (H : IsScalarFlag B b d ⊥ ⊤ A)
    (hi : (∃ i, d i ≠ 0) → Function.Injective ((P₁ ⊓ Qm).subtype.lTensor S)) :
    let h₁ : Q₁ ≤ Q₁.comap X := by
      rw [← comap_map_eq_of_injective F.injective Q₁, hf']
      exact comap_le_comap_of_twist (F := F.toLinearMap) h₀ rel
    scalarFlagIdeal (Subquotient.map X h₀ h₁) (fun i ↦ (q : R) * c i) A ≤
        RingHom.ker (algebraMap R S) ↔
      IsScalarFlag (X.baseChange S) (fun i ↦ algebraMap R S (c i)) d
        ((P₁ ⊓ Q₀).baseChange S) ((P₁ ⊓ Qm).baseChange S)
        (fun j ↦ (P₁ ⊓ (Subquotient.intermediate Q₀ Q₁ (A j)).map F.toLinearMap).baseChange S) := by
  intro h₁
  simpa only [intermediate_map_negativeGradeToShoulder] using
    Module.End.scalarFlagIdeal_le_ker_iff_isScalarFlag_intermediate_map X hH
      (valley_le_comap_of_negativeShoulder hQ h₀ hH) c hi (inf_le_inf_left P₁ hQ)
      (negativeGradeToShoulder hQ hs hf hf') (U := Subquotient.map X h₀ h₁) (q := q)
      (fun _ x _ ↦ negativeGradeToShoulder_map_eq_smul hQ hs hf hf' h₀ hH rel x) H

end QPainleve.ToricQConnection
