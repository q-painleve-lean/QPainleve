/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rank-two dual coordinates and bases adapted to integral functionals

A surjective integral functional can serve as the second coordinate of a basis whose
first vector is a specified primitive vector in its kernel.
-/

public section

namespace Module.Basis

open TauCeti

variable {N : Type*} [AddCommGroup N]

/-- In rank two, a primitive vector in the kernel of a surjective integral functional
extends to a basis with that functional as its second coordinate. -/
theorem exists_basis_zero_eq_coord_one_eq (b₀ : Basis (Fin 2) ℤ N)
    {v : N} (hv : IsPrimitive v) {m : N →+ ℤ} (hmv : m v = 0)
    (hsurj : Function.Surjective m) :
    ∃ d : Basis (Fin 2) ℤ N, d 0 = v ∧ m = (d.coord 1).toAddMonoidHom := by
  obtain ⟨f₀, hf₀⟩ := isPrimitive_def.mp hv
  obtain ⟨c, -, hc⟩ := (b₀.exists_basis_eq_iff 0 v).mpr ⟨f₀, by simp, hf₀⟩
  obtain ⟨w, hw⟩ := hsurj 1
  have hu : IsUnit (m (c 1)) := by
    apply isUnit_of_dvd_one
    refine ⟨c.repr w 1, ?_⟩
    have he := congrArg m (c.sum_repr w)
    rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, hc, hmv, smul_zero, zero_add, hw,
      zsmul_eq_mul, mul_comm] at he
    exact he.symm
  let d := c.unitsSMul fun j ↦ if j = 0 then 1 else hu.unit⁻¹
  have hd : d 0 = v := by simp [d, Basis.unitsSMul_apply, hc]
  have hd₁ : m (d 1) = 1 := by
    dsimp only [d]
    rw [Basis.unitsSMul_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Units.smul_def,
      map_zsmul, zsmul_eq_mul]
    exact hu.val_inv_mul
  have he : m = (d.coord 1).toAddMonoidHom := by
    apply AddMonoidHom.toIntLinearMap_injective
    apply d.ext
    intro j
    fin_cases j
    · have h₀ : m (d 0) = 0 := by rw [hd, hmv]
      simpa [Basis.coord_apply] using h₀
    · simpa [Basis.coord_apply] using hd₁
  exact ⟨d, hd, he⟩

variable {R : Type*} [CommRing R] [Module R N]

/-- Character coordinates in the basis dual to a basis of rays. -/
noncomputable def characterCoordinates (b : Basis (Fin 2) R N) : Dual R N ≃ₗ[R] R × R :=
  b.dualBasis.equivFun.trans (LinearEquiv.finTwoArrow R R)

@[simp] theorem characterCoordinates_apply (b : Basis (Fin 2) R N) (m : Dual R N) :
    characterCoordinates b m = (m (b 0), m (b 1)) := by
  simp [characterCoordinates, LinearEquiv.finTwoArrow_apply, Basis.dualBasis_repr]

@[simp] theorem characterCoordinates_symm_apply_zero (b : Basis (Fin 2) R N) (p : R × R) :
    (characterCoordinates b).symm p (b 0) = p.1 := by
  simpa only [characterCoordinates_apply] using
    congrArg Prod.fst ((characterCoordinates b).apply_symm_apply p)

@[simp] theorem characterCoordinates_symm_apply_one (b : Basis (Fin 2) R N) (p : R × R) :
    (characterCoordinates b).symm p (b 1) = p.2 := by
  simpa only [characterCoordinates_apply] using
    congrArg Prod.snd ((characterCoordinates b).apply_symm_apply p)

/-- A nontrivial free semimodule has a vector and a linear form pairing to one. -/
theorem exists_dual_eval_one (R N : Type*) [CommSemiring R]
    [AddCommMonoid N] [Module R N] [Free R N] [Nontrivial N] :
    ∃ w : N, ∃ m : Dual R N, m w = 1 := by
  let e := Free.chooseBasis R N
  obtain ⟨i⟩ := e.index_nonempty
  exact ⟨e i, e.coord i, by simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]⟩

end Module.Basis
