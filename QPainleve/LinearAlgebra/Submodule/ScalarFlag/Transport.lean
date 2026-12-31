/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-! # Transport and invariance of scalar flags -/

public section

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H

/-- An intertwiner up to a scalar transports a flag, rescaling all
the prescribed eigenvalues by the same factor. -/
theorem map {N : Type*} [AddCommGroup N] [Module R N] {T' : Module.End R N}
    (e : M ≃ₗ[R] N) {u : R} (he : ∀ x, T' (e x) = u • e (T x)) :
    IsScalarFlag T' (fun i ↦ u * c i) d (Q.map e.toLinearMap) (P.map e.toLinearMap)
      (fun j ↦ (F j).map e.toLinearMap) := by
  refine H.of_gradeEquiv (congrArg _ H.first) (congrArg _ H.last)
    (fun _ _ h ↦ map_mono (H.monotone h)) (fun _ ↦ Subquotient.congr e rfl rfl) ?_
  rintro i _ ⟨x, hx, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, he, mul_smul, ← smul_sub, ← _root_.map_smul e (c i), ← map_sub]
  exact smul_mem _ _ (mem_map_of_mem (H.scalar i x hx))

omit H in
/-- Translating the positive flag by the inverse shift gives the flag
from the new intersection to the inverse image of the lattice. -/
theorem map_symm_inf_of_twist {N : Type*} [AddCommGroup N] [Module R N]
    {D : Module.End R M} {D' : Module.End R N} {e : M ≃ₗ[R] N} {q : R}
    {K : Submodule R M} {U : Submodule R N} {L : Fin (n + 1) → Submodule R N}
    (h : IsScalarFlag D' c d (U ⊓ K.map e.toLinearMap) U L)
    (rel : ∀ x, e (D x) = q • D' (e x)) :
    IsScalarFlag D (fun i ↦ q * c i) d (K ⊓ U.map e.symm.toLinearMap)
      (U.map e.symm.toLinearMap) (fun j ↦ (L j).map e.symm.toLinearMap) := by
  have hr (x : N) : D (e.symm x) = q • e.symm (D' x) := by
    apply e.injective
    rw [rel, map_smul, e.apply_symm_apply, e.apply_symm_apply]
  have hm := h.map e.symm hr
  rw [Submodule.map_inf _ e.symm.injective, (map_symm_eq_iff e).mpr rfl, inf_comm] at hm
  exact hm

/-- If the scalars are units and the operator maps the bottom onto itself,
it maps every intermediate stage onto itself. No inverse on the ambient
module is needed. -/
theorem map_eq_self (hQ : Q.map T = Q) (hc : ∀ i, IsUnit (c i)) (j : Fin (n + 1)) :
    (F j).map T = F j := by
  refine le_antisymm (map_le_iff_le_comap.mpr
    (H.invariant (map_le_iff_le_comap.mp hQ.le) j)) ?_
  induction j using Fin.induction with
  | zero => rw [H.first, hQ]
  | succ i ih =>
    intro x hx
    apply (smul_mem_iff_of_isUnit _ (hc i)).mp
    have hl := H.monotone (Fin.castSucc_le_succ i)
    exact (sub_mem_iff_right _ (mem_map_of_mem hx)).mp (map_mono hl (ih (H.scalar i x hx)))

end Submodule.IsScalarFlag

namespace LinearEquiv

open Submodule

noncomputable section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} {T : Module.End R M} {U : Module.End R N} (e : M ≃ₗ[R] N)
    {q : Rˣ} (he : ∀ x, e (T x) = (q : R) • U (e x)) (c : Fin n → R) (d : Fin n → ℕ)
    {Q P : Submodule R M} {Q' P' : Submodule R N}
    (hQ : Q.map e.toLinearMap = Q') (hP : P.map e.toLinearMap = P')

/-- For an intertwiner satisfying `e T = q U e`, the flags with eigenvalues
`q cᵢ` on the source correspond to flags with eigenvalues `cᵢ` on the target.
The actual intermediate submodules are transported in both directions. -/
def scalarFlagMapEquiv :
    {A // IsScalarFlag T (fun i ↦ (q : R) * c i) d Q P A} ≃
      {B // IsScalarFlag U c d Q' P' B} := by
  refine Equiv.subtypeEquiv (Equiv.piCongrRight fun _ ↦
    (Submodule.orderIsoMapComap e).toEquiv) fun A ↦ ?_
  change IsScalarFlag _ _ _ _ _ A ↔ IsScalarFlag U c d Q' P' (fun i ↦ (A i).map e.toLinearMap)
  constructor
  · intro h
    have hu (x) : U (e x) = (↑q⁻¹ : R) • e (T x) :=
      (smul_eq_iff_eq_inv_smul q).mp (he x).symm
    simpa only [← mul_assoc, Units.inv_mul, one_mul, hQ, hP] using h.map e hu
  · intro h
    have hs : Function.Semiconj e T (fun y ↦ (q : R) • U y) := he
    have ht (y) : T (e.symm y) = (q : R) • e.symm (U y) := by
      rw [← map_smul]
      exact (hs.inverse_left e.left_inv e.right_inv y).symm
    simpa only [(map_symm_eq_iff e).mpr hQ, (map_symm_eq_iff e).mpr hP,
      ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id] using h.map e.symm ht

@[simp] theorem scalarFlagMapEquiv_apply
    (A : {A // IsScalarFlag T (fun i ↦ (q : R) * c i) d Q P A}) (j) :
    (scalarFlagMapEquiv e he c d hQ hP A).val j = (A.val j).map e.toLinearMap := by rfl

@[simp] theorem scalarFlagMapEquiv_symm_apply (B : {B // IsScalarFlag U c d Q' P' B}) (j) :
    ((scalarFlagMapEquiv e he c d hQ hP).symm B).val j = (B.val j).map e.symm.toLinearMap :=
  comap_equiv_eq_map_symm e _

end

end LinearEquiv
