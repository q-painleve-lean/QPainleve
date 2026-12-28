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
  have hm {B C : Submodule R (P.Subquotient Q)} :
      intermediate P Q B ≤ intermediate P Q C ↔ B ≤ C := by
    rw [← coe_intermediateOrderIso h, ← coe_intermediateOrderIso h]
    exact (intermediateOrderIso h).le_iff_le
  have hi : Function.Injective (intermediate P Q) := fun _ _ he ↦
    le_antisymm (hm.mp he.le) (hm.mp he.ge)
  have e (i : Fin n) : (intermediate P Q (A i.succ)).Subquotient
      (intermediate P Q (A i.castSucc)) ≃ₗ[R] (A i.succ).Subquotient (A i.castSucc) :=
    quotientSubquotientEquiv (A i.castSucc) (A i.succ)
  constructor
  · intro H
    refine H.of_gradeEquiv (hi ?_) (hi ?_) (fun _ _ hle ↦ hm.mp (H.monotone hle)) e ?_
    · rw [intermediate_bot, inf_eq_right.mpr h]
      exact H.first
    · rw [intermediate_top]
      exact H.last
    · exact fun i ↦ (scalar_intermediate_iff T hp hq (c i) _ _).mp (H.scalar i)
  · intro H
    refine H.of_gradeEquiv ?_ ?_ (fun _ _ hle ↦ hm.mpr (H.monotone hle))
      (fun i ↦ (e i).symm) ?_
    · rw [H.first, intermediate_bot, inf_eq_right.mpr h]
    · rw [H.last, intermediate_top]
    · exact fun i ↦ (scalar_intermediate_iff T hp hq (c i) _ _).mpr (H.scalar i)

/-- Scalar flags on the quotient correspond to scalar flags between
the given endpoints, with the actual intermediate submodules retained. -/
def scalarFlagEquiv (h : Q ≤ P) :
    {A // IsScalarFlag (map T hp hq) c d ⊥ ⊤ A} ≃ {F // IsScalarFlag T c d Q P F} where
  toFun A := ⟨_, (isScalarFlag_intermediate_iff h T hp hq c d A.val).mpr A.property⟩
  invFun F := by
    let A j := (intermediateOrderIso h).symm ⟨F.val j, F.property.mem_Icc j⟩
    refine ⟨A, (isScalarFlag_intermediate_iff h T hp hq c d A).mp ?_⟩
    have H : (fun j ↦ intermediate P Q (A j)) = F.val := by
      funext j
      dsimp only [A]
      rw [← coe_intermediateOrderIso h, OrderIso.apply_symm_apply]
    rw [H]
    exact F.property
  left_inv A := by
    apply Subtype.ext
    funext j
    apply (intermediateOrderIso h).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext (coe_intermediateOrderIso h _).symm
  right_inv F := by
    apply Subtype.ext
    funext j
    dsimp only
    rw [← coe_intermediateOrderIso h, OrderIso.apply_symm_apply]

@[simp] theorem scalarFlagEquiv_apply (A : {A // IsScalarFlag (map T hp hq) c d ⊥ ⊤ A})
    (j : Fin (n + 1)) :
    (scalarFlagEquiv T hp hq c d h A).val j = intermediate P Q (A.val j) := by rfl

@[simp] theorem scalarFlagEquiv_symm_apply (F : {F // IsScalarFlag T c d Q P F})
    (j : Fin (n + 1)) :
    ((scalarFlagEquiv T hp hq c d h).symm F).val j =
      (intermediateOrderIso h).symm ⟨F.val j, F.property.mem_Icc j⟩ := by rfl

end Submodule.Subquotient
