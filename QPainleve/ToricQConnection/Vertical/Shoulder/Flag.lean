/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Vertical.Shoulder.Basic
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intersection

/-!
# Intermediate lattices in a vertical modification

Passing between flags on a quotient and flags in its defining interval
commutes with both shoulder comparisons. For the negative flag, translate
each stage and intersect with the positive bound. To reverse this operation,
add the negative bound at the valley before translating back.
-/

public noncomputable section

open Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {P₀ P₁ Qm Q₀ Q₁ : Submodule R M} {X : Module.End R M}

section Positive

/-- On the positive side, passing to representatives of the shoulder
flag gives exactly the existing intersection correspondence of flags. -/
theorem positiveShoulderFlagEquiv_trans_scalarFlagEquiv
    (hP : P₁ ≤ P₀) (hs : P₀ ≤ P₁ ⊔ Q₀)
    (h₀ : P₀ ≤ P₀.comap X) (h₁ : P₁ ≤ P₁.comap X) (hQ : Q₀ ≤ Q₀.comap X)
    (c : Fin n → R) (d : Fin n → ℕ) :
    let hH : P₀ ⊓ Q₀ ≤ (P₀ ⊓ Q₀).comap X := fun _ hx ↦ ⟨h₀ hx.1, hQ hx.2⟩
    let hK : P₁ ⊓ Q₀ ≤ (P₁ ⊓ Q₀).comap X := fun _ hx ↦ ⟨h₁ hx.1, hQ hx.2⟩
    (positiveShoulderFlagEquiv hP hs h₀ h₁ hH c d).trans
        (Subquotient.scalarFlagEquiv X hH hK c d (inf_le_inf_right Q₀ hP)) =
      (Subquotient.scalarFlagEquiv X h₀ h₁ c d hP).trans (scalarFlagInfEquiv hP hQ h₁ hs) := by
  intro hH hK
  apply Equiv.ext
  intro A
  apply Subtype.ext
  funext j
  rw [Equiv.trans_apply, Equiv.trans_apply, Subquotient.scalarFlagEquiv_apply,
    positiveShoulderFlagEquiv_apply, Subquotient.intermediate_comap_infSubquotientEquivOfLeSup,
    scalarFlagInfEquiv_apply, Subquotient.scalarFlagEquiv_apply]

end Positive

section Negative

variable (hQ : Q₀ ≤ Qm) (hs : Qm ≤ P₁ ⊔ Q₀)
    {F : M ≃ₗ[R] M} (hf : Q₀.map F.toLinearMap = Qm) (hf' : Q₁.map F.toLinearMap = Q₀)
    (h₀ : Q₀ ≤ Q₀.comap X)
    (hH : P₁ ⊓ Qm ≤ (P₁ ⊓ Qm).comap X)
    {q : Rˣ} (rel : ∀ x, F (X x) = (q : R) • X (F x))
    (c : Fin n → R) (d : Fin n → ℕ)

local notation "h₁" =>
  Eq.subst (motive := fun L : Submodule R M ↦ L ≤ L.comap X)
    (Iff.mpr (OrderIso.symm_apply_eq (orderIsoMapComap F) (x := Q₁) (y := Q₀)) hf'.symm)
    (comap_le_comap_of_twist (F := F.toLinearMap) (X := X) h₀ rel)
local notation "hK" => valley_le_comap_of_negativeShoulder hQ h₀ hH

local notation "v" => (fun i ↦ (q : R) * c i)
local notation "ψ" => negativeShoulderFlagEquiv hQ hs hf hf' h₀ hH rel c d
local notation "h₁₀" =>
  (Iff.mp (map_le_map_iff_of_injective F.injective _ _) (hf'.le.trans (hQ.trans hf.ge)))
local notation "α" => Subquotient.scalarFlagEquiv X h₀ h₁ v d h₁₀
local notation "β" => Subquotient.scalarFlagEquiv X hH hK c d (inf_le_inf_left P₁ hQ)

/-- Negative flags of intermediate lattices at the initial grade
correspond to flags increasing from the valley to the translated lattice. -/
def negativeIntervalFlagEquiv :
    {A // IsScalarFlag X v d Q₁ Q₀ A} ≃
      {B // IsScalarFlag X c d (P₁ ⊓ Q₀) (P₁ ⊓ Qm) B} :=
  (α).symm.trans ((ψ).trans (β))

local notation "φ" => negativeIntervalFlagEquiv hQ hs hf hf' h₀ hH rel c d

/-- Each lattice in the initial flag is translated and then cut by the
positive bound at the valley. -/
@[simp] theorem negativeIntervalFlagEquiv_apply (A : {A // IsScalarFlag X v d Q₁ Q₀ A}) (j) :
    (φ A).val j = P₁ ⊓ (A.val j).map F.toLinearMap := by
  rw [negativeIntervalFlagEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Subquotient.scalarFlagEquiv_apply, negativeShoulderFlagEquiv_apply,
    intermediate_map_negativeGradeToShoulder, ← Subquotient.scalarFlagEquiv_apply h₁₀ X h₀ h₁ v d,
    Equiv.apply_symm_apply]

/-- Adjoining the denominator before inverse translation recovers the
original lattice at every stage. -/
@[simp] theorem negativeIntervalFlagEquiv_symm_apply
    (B : {B // IsScalarFlag X c d (P₁ ⊓ Q₀) (P₁ ⊓ Qm) B}) (j) :
    ((φ).symm B).val j = (Q₀ ⊔ B.val j).map F.symm.toLinearMap := by
  rw [negativeIntervalFlagEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_trans_apply,
    Subquotient.scalarFlagEquiv_apply, negativeShoulderFlagEquiv_symm_apply,
    intermediate_map_negativeGradeToShoulder_symm,
    ← Subquotient.scalarFlagEquiv_apply (inf_le_inf_left P₁ hQ) X hH hK c d,
    Equiv.apply_symm_apply]

end Negative

end QPainleve.ToricQConnection
