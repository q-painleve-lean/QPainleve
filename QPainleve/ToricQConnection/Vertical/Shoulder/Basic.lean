/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Intersection
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-!
# Flags on the two sides of a vertical lattice modification

Use one cut of two decreasing filtrations. Write `P₀, P₁` for consecutive
positive steps and `Qm, Q₀, Q₁` for consecutive negative steps. The two
lattices `P₀ ⊓ Q₀` and `P₁ ⊓ Qm` share the valley `P₁ ⊓ Q₀`. A cover
`P₁ ⊔ Q₀ = ⊤` suffices for both quotient comparisons. We only need
the relevant numerators to lie in that sum.

The positive quotient uses the second isomorphism theorem directly.
On the negative side, the translator carries `Q₀ / Q₁` to `Qm / Q₀`.
If `F X = q X F`, the negative shoulder has values `ξᵢ` when the initial
grade has values `q ξᵢ`. The stage formulas keep the two flags separate
even if some values coincide.
-/

public noncomputable section

open Submodule

namespace QPainleve.ToricQConnection

section Negative

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P₁ Qm Q₀ Q₁ : Submodule R M} (hQ : Q₀ ≤ Qm) (hs : Qm ≤ P₁ ⊔ Q₀)

local notation "H" => (P₁ ⊓ Qm)
local notation "K" => (P₁ ⊓ Q₀)

local notation "e" => subquotientEquivOfInf hQ (hs.trans_eq (sup_comm P₁ Q₀))
  (inf_comm P₁ Qm) (inf_comm P₁ Q₀)

variable {F : M ≃ₗ[R] M} (hf : Q₀.map F.toLinearMap = Qm) (hf' : Q₁.map F.toLinearMap = Q₀)

local notation "f" => Subquotient.congr F hf hf'

/-- Translate the initial negative grade and identify it with the
negative shoulder. Its inverse first takes the class in the negative
grade below zero and then applies the inverse translator. -/
def negativeGradeToShoulder : Q₀.Subquotient Q₁ ≃ₗ[R] (H).Subquotient K :=
  (f).trans (e).symm

local notation "g" => negativeGradeToShoulder hQ hs hf hf'

@[simp] theorem negativeGradeToShoulder_symm_mk (x : ↥H) :
    (g).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨F.symm x, map_le_iff_le_comap.mp
        ((map_symm_eq_iff F).mpr hf).le x.prop.2⟩ : Q₀) := by
  rw [negativeGradeToShoulder, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    subquotientEquivOfInf_mk, Subquotient.congr_symm, Subquotient.congr_mk]
  rfl

/-- A representative on the shoulder represents the translated class exactly
when it differs from the translated representative by an element of `Q₀`. -/
theorem negativeGradeToShoulder_mk_eq_mk_iff (x : Q₀) (y : ↥H) :
    g (Submodule.Quotient.mk x) = Submodule.Quotient.mk y ↔ F x - y ∈ Q₀ := by
  rw [negativeGradeToShoulder, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    Subquotient.congr_mk, subquotientEquivOfInf_mk, Subquotient.mk_eq_mk_iff]
  rfl

/-- The translated stage consists of the translated representatives
satisfying the positive bound. -/
@[simp] theorem intermediate_map_negativeGradeToShoulder (A : Submodule R (Q₀.Subquotient Q₁)) :
    Subquotient.intermediate H K (A.map (g).toLinearMap) =
      P₁ ⊓ (Subquotient.intermediate Q₀ Q₁ A).map F.toLinearMap := by
  rw [negativeGradeToShoulder, LinearEquiv.coe_trans, Submodule.map_comp,
    ← comap_equiv_eq_map_symm, Subquotient.intermediate_comap_subquotientEquivOfInf,
    (Subquotient.map_intermediate_eq_iff F hf hf' A _).mpr rfl, inf_comm]

/-- Recover a stage of the initial negative grade from a shoulder stage
by adjoining the denominator before applying the inverse translator. -/
@[simp] theorem intermediate_map_negativeGradeToShoulder_symm
    (B : Submodule R ((H).Subquotient K)) :
    Subquotient.intermediate Q₀ Q₁ (B.map (g).symm.toLinearMap) =
      (Q₀ ⊔ Subquotient.intermediate H K B).map F.symm.toLinearMap := by
  symm
  rw [map_symm_eq_iff, ← Subquotient.intermediate_map_subquotientEquivOfInf hQ
    (hs.trans_eq (sup_comm P₁ Q₀)) (inf_comm P₁ Qm) (inf_comm P₁ Q₀)]
  apply (Subquotient.map_intermediate_eq_iff F hf hf' _ _).mpr
  rw [← map_symm_eq_iff, ← Submodule.map_comp]
  rfl

variable {X : Module.End R M} (h₀ : Q₀ ≤ Q₀.comap X)
    (hH : P₁ ⊓ Qm ≤ (P₁ ⊓ Qm).comap X)
    {q : R} (rel : ∀ x, F (X x) = q • X (F x))

include hf' h₀ rel in
/-- The translator pulls stability of the current negative step back to
the next step, even when the intertwining scalar is not a unit. -/
theorem negativeStep_le_comap : Q₁ ≤ Q₁.comap X := by
  intro x hx
  have he : Q₀.comap F.toLinearMap = Q₁ := by
    rw [← hf', comap_map_eq_of_injective F.injective]
  change X x ∈ Q₁
  rw [← he, mem_comap, LinearEquiv.coe_toLinearMap, rel]
  exact Q₀.smul_mem q (h₀ (map_le_iff_le_comap.mp hf'.le hx))

include hQ h₀ hH in
/-- Stability of the negative shoulder numerator and the current negative
step implies stability of their intersection, the valley. -/
theorem valley_le_comap_of_negativeShoulder : P₁ ⊓ Q₀ ≤ (P₁ ⊓ Q₀).comap X :=
  fun _ hx ↦ ⟨(hH ⟨hx.1, hQ hx.2⟩).1, h₀ hx.2⟩

local notation "h₁" => negativeStep_le_comap hf' h₀ rel
local notation "hK" => valley_le_comap_of_negativeShoulder hQ h₀ hH

/-- Returning a class by the inverse translator multiplies the action
on the shoulder by `q`. -/
theorem map_negativeGradeToShoulder_symm_eq_smul (y : (H).Subquotient K) :
    Subquotient.map X h₀ h₁ ((g).symm y) =
      q • (g).symm (Subquotient.map X hH hK y) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [negativeGradeToShoulder_symm_mk, Subquotient.map_mk, Subquotient.map_mk,
    negativeGradeToShoulder_symm_mk, ← Submodule.Quotient.mk_smul]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  have h : Function.Semiconj F X (fun y ↦ q • X y) := rel
  change X (F.symm x) = q • F.symm (X x)
  rw [← map_smul]
  exact (h.inverse_left F.left_inv F.right_inv x).symm

/-- The translated action satisfies the same intertwining law on the two quotients,
even if the scalar is not invertible. -/
theorem negativeGradeToShoulder_map_eq_smul (x : Q₀.Subquotient Q₁) :
    g (Subquotient.map X h₀ h₁ x) = q • Subquotient.map X hH hK (g x) := by
  have h : Function.Semiconj (g).symm (fun y ↦ q • Subquotient.map X hH hK y)
      (Subquotient.map X h₀ h₁) := fun y ↦ by
    rw [map_smul, map_negativeGradeToShoulder_symm_eq_smul hQ hs hf hf' h₀ hH rel]
  exact h.inverse_left (g).symm.left_inv (g).symm.right_inv x

/-- The forward translator scales the action by the inverse unit. -/
theorem map_negativeGradeToShoulder_eq_inv_smul {u : Rˣ} (hu : ∀ x, F (X x) = (u : R) • X (F x))
    (x : Q₀.Subquotient Q₁) :
    Subquotient.map X hH hK (g x) =
      (↑u⁻¹ : R) • g (Subquotient.map X h₀ (negativeStep_le_comap hf' h₀ hu) x) :=
  (smul_eq_iff_eq_inv_smul u).mp
    (negativeGradeToShoulder_map_eq_smul hQ hs hf hf' h₀ hH hu x).symm

end Negative

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {P₀ P₁ Qm Q₀ Q₁ : Submodule R M} {X : Module.End R M}

section Positive

variable (hP : P₁ ≤ P₀) (hs : P₀ ≤ P₁ ⊔ Q₀)
    (h₀ : P₀ ≤ P₀.comap X) (h₁ : P₁ ≤ P₁.comap X)
    (hH : P₀ ⊓ Q₀ ≤ (P₀ ⊓ Q₀).comap X)
    (c : Fin n → R) (d : Fin n → ℕ)

local notation "hK" =>
  le_trans (le_inf (le_trans inf_le_left h₁)
    (le_trans (inf_le_inf_right Q₀ hP) (le_trans hH (comap_mono inf_le_right))))
    (ge_of_eq (comap_inf P₁ Q₀ X))

local notation "e" => infSubquotientEquivOfLeSup hP hs

/-- The positive flag on the initial grade and the flag on the positive
shoulder have the same eigenvalues and ranks. -/
def positiveShoulderFlagEquiv :
    {A // IsScalarFlag (Subquotient.map X h₀ h₁) c d ⊥ ⊤ A} ≃
      {B // IsScalarFlag (Subquotient.map X hH hK) c d ⊥ ⊤ B} := by
  have he (x) : e (Subquotient.map X hH hK x) =
      (↑(1 : Rˣ) : R) • Subquotient.map X h₀ h₁ (e x) := by
    rw [Units.val_one, one_smul, infSubquotientEquivOfLeSup_map hP hs hP hs X h₀ h₁]
  exact ((e).scalarFlagMapEquiv he c d (Q := ⊥) (P := ⊤) (Q' := ⊥) (P' := ⊤)
    (by rw [Submodule.map_bot]) (by rw [Submodule.map_top, LinearEquiv.range])).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp)

@[simp] theorem positiveShoulderFlagEquiv_apply
    (A : {A // IsScalarFlag (Subquotient.map X h₀ h₁) c d ⊥ ⊤ A}) (j) :
    (positiveShoulderFlagEquiv hP hs h₀ h₁ hH c d A).val j =
      (A.val j).comap (e).toLinearMap := by
  rw [comap_equiv_eq_map_symm]
  simp only [positiveShoulderFlagEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    LinearEquiv.scalarFlagMapEquiv_symm_apply]

@[simp] theorem positiveShoulderFlagEquiv_symm_apply
    (B : {B // IsScalarFlag (Subquotient.map X hH hK) c d ⊥ ⊤ B}) (j) :
    ((positiveShoulderFlagEquiv hP hs h₀ h₁ hH c d).symm B).val j =
      (B.val j).map (e).toLinearMap := by
  simp only [positiveShoulderFlagEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.subtypeEquivRight_symm_apply, LinearEquiv.scalarFlagMapEquiv_apply]

end Positive

section NegativeFlags

variable (hQ : Q₀ ≤ Qm) (hs : Qm ≤ P₁ ⊔ Q₀)
    {F : M ≃ₗ[R] M} (hf : Q₀.map F.toLinearMap = Qm) (hf' : Q₁.map F.toLinearMap = Q₀)

local notation "g" => negativeGradeToShoulder hQ hs hf hf'

variable (h₀ : Q₀ ≤ Q₀.comap X)
    (hH : P₁ ⊓ Qm ≤ (P₁ ⊓ Qm).comap X)
    {q : Rˣ} (rel : ∀ x, F (X x) = (q : R) • X (F x))
    (c : Fin n → R) (d : Fin n → ℕ)

local notation "h₁" => negativeStep_le_comap hf' h₀ rel
local notation "hK" => valley_le_comap_of_negativeShoulder hQ h₀ hH

/-- Negative flags of values `q ξᵢ` on the initial grade correspond
bijectively to flags of values `ξᵢ` on the negative shoulder. -/
def negativeShoulderFlagEquiv :
    {A // IsScalarFlag (Subquotient.map X h₀ h₁) (fun i ↦ (q : R) * c i) d ⊥ ⊤ A} ≃
      {B // IsScalarFlag (Subquotient.map X hH hK) c d ⊥ ⊤ B} :=
  (g).scalarFlagMapEquiv
    (negativeGradeToShoulder_map_eq_smul hQ hs hf hf' h₀ hH rel) c d
    (by rw [Submodule.map_bot]) (by rw [Submodule.map_top, LinearEquiv.range])

local notation "φ" => negativeShoulderFlagEquiv hQ hs hf hf' h₀ hH rel c d

@[simp] theorem negativeShoulderFlagEquiv_apply
    (A : {A // IsScalarFlag (Subquotient.map X h₀ h₁) (fun i ↦ (q : R) * c i) d ⊥ ⊤ A}) (j) :
    (φ A).val j = (A.val j).map (g).toLinearMap := by
  apply LinearEquiv.scalarFlagMapEquiv_apply

@[simp] theorem negativeShoulderFlagEquiv_symm_apply
    (B : {B // IsScalarFlag (Subquotient.map X hH hK) c d ⊥ ⊤ B}) (j) :
    ((φ).symm B).val j = (B.val j).map (g).symm.toLinearMap := by
  apply LinearEquiv.scalarFlagMapEquiv_symm_apply

end NegativeFlags

end QPainleve.ToricQConnection
