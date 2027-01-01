/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Surjectivity

/-! # Inverting the operator on an ordered scalar flag -/

public section

open scoped Pointwise

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    {e : M ≃ₗ[R] M} {t : Fin r → Rˣ} {d : Fin r → ℕ}
    {Q P : Submodule R M} {L : Fin (r + 1) → Submodule R M}

/-- Inverting the operator inverts each graded value in place. Surjectivity
on the upper endpoint suffices to obtain invariance of all the steps. -/
theorem IsScalarFlag.inv (h : IsScalarFlag e.toLinearMap (fun i ↦ ↑(t i)) d Q P L)
    (hp : e • P = P) :
    IsScalarFlag (e⁻¹).toLinearMap (fun i ↦ ↑(t i)⁻¹) d Q P L := by
  refine { h with scalar := fun i x hx ↦ ?_ }
  have hi : e⁻¹ • L i.succ = L i.succ :=
    inv_smul_eq_iff.mpr (h.map_eq_self_of_map_last hp i.succ).symm
  have hx' : e.symm x ∈ L i.succ := map_le_iff_le_comap.mp hi.le hx
  have hs := (L i.castSucc).smul_mem (↑(t i)⁻¹ : R) (h.scalar i _ hx')
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, smul_sub, smul_smul,
    Units.inv_mul, one_smul, sub_mem_comm_iff] at hs
  exact hs

/-- An automorphism preserving the upper endpoint and its inverse
determine the same flags with reciprocal prescribed values. -/
theorem isScalarFlag_inv_iff (hp : e • P = P) :
    IsScalarFlag (e⁻¹).toLinearMap (fun i ↦ ↑(t i)⁻¹) d Q P L ↔
      IsScalarFlag e.toLinearMap (fun i ↦ ↑(t i)) d Q P L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.inv hp⟩
  have hi : e⁻¹ • P = P := inv_smul_eq_iff.mpr hp.symm
  simpa only [inv_inv] using IsScalarFlag.inv (t := fun i ↦ (t i)⁻¹) h hi

end Submodule
