/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-!
# Scalar flags in an interval and on its subquotient

Pull a flag back stage by stage. The resulting chain has the same
successive quotients, with the same scalar conditions. This gives
a correspondence of flags without requiring eigenvalue separation.
-/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {P Q : Submodule R M} (h : Q ≤ P)
    (T : Module.End R M) (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T)
    (c : Fin n → R) (d : Fin n → ℕ)

include h in
/-- The inverse image chain is a scalar flag exactly when the flag in
the subquotient is. This includes the prescribed ranks of all factors. -/
theorem isScalarFlag_intermediate_iff (A : Fin (n + 1) → Submodule R (P.Subquotient Q)) :
    IsScalarFlag T c d Q P (fun j ↦ intermediate P Q (A j)) ↔
      IsScalarFlag (map T hp hq) c d ⊥ ⊤ A := by
  have e (i : Fin n) : (intermediate P Q (A i.succ)).Subquotient
      (intermediate P Q (A i.castSucc)) ≃ₗ[R] (A i.succ).Subquotient (A i.castSucc) := by
    rw [intermediate_def, intermediate_def]
    exact quotientSubquotientEquiv (A i.castSucc) (A i.succ)
  constructor
  · intro H
    refine H.of_gradeEquiv (intermediate_injective P Q ?_) (intermediate_injective P Q ?_)
      (fun _ _ hle ↦ intermediate_le_intermediate_iff.mp (H.monotone hle)) e ?_
    · rw [intermediate_bot, inf_eq_right.mpr h]
      exact H.first
    · rw [intermediate_top]
      exact H.last
    · exact fun i ↦ (scalar_intermediate_iff T hp hq (c i) _ _).mp (H.scalar i)
  · intro H
    refine H.of_gradeEquiv ?_ ?_
      (fun _ _ hle ↦ intermediate_le_intermediate_iff.mpr (H.monotone hle))
      (fun i ↦ (e i).symm) ?_
    · rw [H.first, intermediate_bot, inf_eq_right.mpr h]
    · rw [H.last, intermediate_top]
    · exact fun i ↦ (scalar_intermediate_iff T hp hq (c i) _ _).mpr (H.scalar i)

private theorem coe_interval_symm (h : Q ≤ P) (A : Submodule R (P.Subquotient Q)) :
    ((iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
      (by rw [map_comap_subtype, inf_eq_right.mpr h])).symm A).val = intermediate P Q A := by
  let e := iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
    (show (Q.comap P.subtype).map P.subtype = Q by rw [map_comap_subtype, inf_eq_right.mpr h])
  rw [← inf_eq_right.mpr (e.symm A).property.2, ← map_comap_subtype, intermediate_def]
  congr 1
  ext x
  exact mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff _ _ A x

/-- Scalar flags on the quotient correspond to scalar flags between
the given endpoints, with the actual intermediate submodules retained. -/
def scalarFlagEquiv (h : Q ≤ P) :
    {A // IsScalarFlag (map T hp hq) c d ⊥ ⊤ A} ≃ {F // IsScalarFlag T c d Q P F} := by
  have hr : (Q.comap P.subtype).map P.subtype = Q := by
    rw [map_comap_subtype, inf_eq_right.mpr h]
  let e := iccOrderIsoQuotientOfMapEq (Q.comap P.subtype) hr
  let g : (Fin (n + 1) → Submodule R (P.Subquotient Q)) ≃
      {F : Fin (n + 1) → Submodule R M // ∀ j, F j ∈ Set.Icc Q P} :=
    (Equiv.piCongrRight fun _ ↦ e.symm.toEquiv).trans Equiv.subtypePiEquivPi.symm
  refine (g.subtypeEquiv (q := fun F ↦ IsScalarFlag T c d Q P F.val) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtype (fun H ↦ H.mem_Icc))
  intro A
  have he : (g A).val = fun i ↦ intermediate P Q (A i) := by
    funext j
    exact coe_interval_symm h (A j)
  rw [he, isScalarFlag_intermediate_iff h]

@[simp] theorem scalarFlagEquiv_apply (A : {A // IsScalarFlag (map T hp hq) c d ⊥ ⊤ A})
    (j : Fin (n + 1)) :
    (scalarFlagEquiv T hp hq c d h A).val j = intermediate P Q (A.val j) :=
  coe_interval_symm h (A.val j)

@[simp] theorem scalarFlagEquiv_symm_apply (F : {F // IsScalarFlag T c d Q P F})
    (j : Fin (n + 1)) :
    ((scalarFlagEquiv T hp hq c d h).symm F).val j =
      iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
        (by rw [map_comap_subtype, inf_eq_right.mpr h]) ⟨F.val j, F.property.mem_Icc j⟩ := by rfl

end Submodule.Subquotient
