/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Basic
public import QPainleve.ToricQConnection.Cyclic.Subquotient.Turn
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate

/-! # Flags on the cyclic quotient and intermediate lattices -/

public noncomputable section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

namespace HasCyclicStep

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ} {L : Submodule R M}
    (c : HasCyclicStep z F m a u v L) (rel : F * z = smulOfUnit p * z * F)
    (t : Fin r → R) (d : Fin r → ℕ)

local notation "G" => z ^ (-a) * F ^ (m : ℤ)
local notation "T" => z ^ u * F ^ v
local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2

-- Rewrite the opaque quotient operator once for both the equivalence and
-- its action on the underlying flags.
private def scalarFlagEquivWithApply :
    {e : {B // IsScalarFlag (c.quotientTurn rel) (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B} ≃
        {C // HasCyclicFlag p z F m a u v t d L C} //
      ∀ B (j : Fin (r + 1)), (e B).val j = Subquotient.intermediate L ((T) • L) (B.val j)} := by
  rw [c.quotientTurn_eq_map rel]
  refine ⟨(Subquotient.scalarFlagEquiv (G).toLinearMap (map_le_iff_le_comap.mp c.turn.le)
      (map_le_iff_le_comap.mp (c.turn_parameter (smulOfUnit_commute p z)
        (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)).le)
      (fun i ↦ (↑(p ^ κ) : R) * t i) d c.step).trans
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨rel, c, h⟩, fun h ↦ h.flag⟩), ?_⟩
  intro B j
  exact Subquotient.scalarFlagEquiv_apply ..

/-- Flags on the first quotient are equivalent to refinements of the
cyclic lattice, including the normalization of all graded values. -/
def scalarFlagEquiv :
    {B // IsScalarFlag (c.quotientTurn rel)
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B} ≃ {C // HasCyclicFlag p z F m a u v t d L C} :=
  (c.scalarFlagEquivWithApply rel t d).val

@[simp] theorem scalarFlagEquiv_apply
    (B : {B // IsScalarFlag (c.quotientTurn rel)
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B}) (j : Fin (r + 1)) :
    (c.scalarFlagEquiv rel t d B).val j = Subquotient.intermediate L ((T) • L) (B.val j) :=
  (c.scalarFlagEquivWithApply rel t d).property B j

@[simp] theorem scalarFlagEquiv_symm_apply (C : {C // HasCyclicFlag p z F m a u v t d L C})
    (j : Fin (r + 1)) :
    ((c.scalarFlagEquiv rel t d).symm C).val j =
      iccOrderIsoQuotientOfMapEq (((T) • L).comap L.subtype)
        (by rw [map_comap_subtype, inf_eq_right.mpr c.step])
        ⟨C.val j, C.property.flag.mem_Icc j⟩ := by
  obtain ⟨B, rfl⟩ := (c.scalarFlagEquiv rel t d).surjective C
  rw [Equiv.symm_apply_apply]
  apply (iccOrderIsoQuotientOfMapEq (((T) • L).comap L.subtype)
    (by rw [map_comap_subtype, inf_eq_right.mpr c.step])).symm.injective
  rw [OrderIso.symm_apply_apply]
  apply Subtype.ext
  exact (Subquotient.coe_iccOrderIsoQuotientOfMapEq_symm c.step (B.val j)).trans
    (c.scalarFlagEquiv_apply rel t d B j).symm

end HasCyclicStep

end QPainleve.ToricQConnection
