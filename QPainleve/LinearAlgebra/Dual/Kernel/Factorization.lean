/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import QPainleve.LinearAlgebra.Dual.Lift
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Detecting factorization on solutions

Let the variables form a finite projective module and the equations
take values in a projective module. A map to another projective module
vanishes on all solutions over all test algebras precisely when it
factors through the equations. The tautological solution over the
symmetric algebra detects each row of the map, even if the kernel over the ground ring is zero.
-/

public section

open Module TensorProduct TauCeti

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {M : Type v} {N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (a : M →ₗ[R] P)

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- Every row of a map vanishing on all solutions is a combination of the
equations. The target of the map can be arbitrary. -/
theorem range_dualMap_le_of_forall_ker_baseChange_le
    (h : ∀ (S : Type (max u v)) [CommRing S] [Algebra R S],
      ker (d.baseChange S) ≤ ker (a.baseChange S)) :
    range a.dualMap ≤ range d.dualMap := by
  let S := SymmetricAlgebra R C
  let i := SymmetricAlgebra.ι R C
  let x := (d.kerBaseChangeEquivLinearPoints S).symm i
  rintro _ ⟨φ, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply SymmetricAlgebra.ι_injective R C
  have hx : d.kerBaseChangeEquivLinearPoints S x = i :=
    LinearEquiv.apply_symm_apply _ _
  change i (Submodule.Quotient.mk (φ.comp a)) = i 0
  rw [map_zero, ← hx, kerBaseChangeEquivLinearPoints_apply_mk,
    ← Module.Dual.baseChangeEvaluation_one_tmul_baseChange, mem_ker.mp (h S x.property), map_zero]

variable [Projective R P]

/-- Factorization through the equations can be checked on solutions over
all test algebras. Neither target needs to be finitely generated. -/
theorem exists_comp_eq_iff_forall_ker_baseChange_le :
    (∃ b : N →ₗ[R] P, b ∘ₗ d = a) ↔
      ∀ (S : Type (max u v)) [CommRing S] [Algebra R S],
      ker (d.baseChange S) ≤ ker (a.baseChange S) := by
  constructor
  · rintro ⟨b, rfl⟩ S _ _
    rw [baseChange_comp]
    exact ker_le_ker_comp _ _
  · intro h
    obtain ⟨n, p, q, hp⟩ := a.exists_comp_comp_eq_self_of_projective
    have h' := d.range_dualMap_le_of_forall_ker_baseChange_le a h
    obtain ⟨b, hb⟩ := (d.exists_comp_eq_iff_range_dualMap_le (p ∘ₗ a)).mpr (by
      rw [← dualMap_comp_dualMap]
      exact (range_comp_le_range _ _).trans h')
    exact ⟨q ∘ₗ b, by rw [comp_assoc, hb, ← comp_assoc, hp]⟩

/-- Two lifts agree on solutions over every algebra if and only if their
difference factors through the equations. -/
theorem exists_comp_sub_iff_forall_mem_ker_baseChange_apply_eq (b : M →ₗ[R] P) :
    (∃ c : N →ₗ[R] P, c ∘ₗ d = a - b) ↔
      ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] (x : ker (d.baseChange S)),
        a.baseChange S x.val = b.baseChange S x.val := by
  rw [exists_comp_eq_iff_forall_ker_baseChange_le]
  simp only [le_iff_mem_imp_mem, baseChange_sub, mem_ker, LinearMap.sub_apply,
    sub_eq_zero, Subtype.forall]

end LinearMap
