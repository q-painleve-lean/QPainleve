/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Basic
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

/-- The raw turn acting on the cyclic quotient. -/
def quotientTurn : Module.End R (L.Subquotient ((T) • L)) :=
  Subquotient.map (G).toLinearMap (map_le_iff_le_comap.mp c.turn.le)
    (map_le_iff_le_comap.mp (c.turn_parameter (smulOfUnit_commute p z)
      (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)).le)

@[simp] theorem quotientTurn_mk (x : L) :
    c.quotientTurn rel (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(G) x, map_le_iff_le_comap.mp c.turn.le x.property⟩ : L) :=
  Subquotient.map_mk ..

/-- The turn on the cyclic quotient is invertible, independently of
whether the quotient is finite or projective. -/
theorem quotientTurn_bijective : Function.Bijective (c.quotientTurn rel) := by
  have he := c.turn_parameter (smulOfUnit_commute p z)
    (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)
  have heq : c.quotientTurn rel = (Subquotient.congr (G) c.turn he).toLinearMap :=
    (Subquotient.coe_congr (G) c.turn he).symm
  rw [heq]
  exact (Subquotient.congr (G) c.turn he).bijective

/-- Flags on the first quotient are equivalent to refinements of the
cyclic lattice, including the normalization of all graded values. -/
def scalarFlagEquiv :
    {B // IsScalarFlag (c.quotientTurn rel)
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B} ≃ {C // HasCyclicFlag p z F m a u v t d L C} :=
  (Subquotient.scalarFlagEquiv (G).toLinearMap (map_le_iff_le_comap.mp c.turn.le)
    (map_le_iff_le_comap.mp (c.turn_parameter (smulOfUnit_commute p z)
      (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)).le)
    (fun i ↦ (↑(p ^ κ) : R) * t i) d c.step).trans
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨rel, c, h⟩, fun h ↦ h.flag⟩)

@[simp] theorem scalarFlagEquiv_apply
    (B : {B // IsScalarFlag (c.quotientTurn rel)
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B}) (j : Fin (r + 1)) :
    (c.scalarFlagEquiv rel t d B).val j = Subquotient.intermediate L ((T) • L) (B.val j) :=
  Subquotient.scalarFlagEquiv_apply ..

@[simp] theorem scalarFlagEquiv_symm_apply (C : {C // HasCyclicFlag p z F m a u v t d L C})
    (j : Fin (r + 1)) :
    ((c.scalarFlagEquiv rel t d).symm C).val j =
      iccOrderIsoQuotientOfMapEq (((T) • L).comap L.subtype)
        (by rw [map_comap_subtype, inf_eq_right.mpr c.step])
        ⟨C.val j, C.property.flag.mem_Icc j⟩ :=
  Subquotient.scalarFlagEquiv_symm_apply c.step (G).toLinearMap
    (map_le_iff_le_comap.mp c.turn.le)
    (map_le_iff_le_comap.mp (c.turn_parameter (smulOfUnit_commute p z)
      (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)).le)
    (fun i ↦ (↑(p ^ κ) : R) * t i) d ⟨C.val, C.property.flag⟩ j

end HasCyclicStep

end QPainleve.ToricQConnection
