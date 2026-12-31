/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Fan.Ray
public import QPainleve.LinearAlgebra.Determinant.Dual.Basic

/-!
# Rays of rank-two toric fans

In rank two, a surjective integral character vanishing on a ray generates its annihilator,
and the determinant pairing separates distinct rays and identifies primitive vectors on the
line of a ray up to sign.

## Main declarations

* `TauCeti.Toric.Fan.Ray.ne_of_detDualEquiv_ne_zero` and
  `Module.Basis.ray_neighbors_ne_of_det`: separation of rays by the determinant pairing.
* `TauCeti.Toric.Fan.Ray.exists_zsmul_eq_of_apply_primitiveGenerator_eq_zero`: annihilator
  generation in rank two.
* `TauCeti.Toric.Fan.Ray.eq_or_eq_neg_of_detDualEquiv_eq_zero`: a primitive vector pairing to `0`
  with a ray generator equals that generator or its negative.
-/

public noncomputable section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- A nonzero determinant of primitive generators separates the corresponding rays. -/
theorem Ray.ne_of_detDualEquiv_ne_zero (b : Module.Basis (Fin 2) ℤ N) {ρ τ : Φ.Ray}
    (hd : b.detDualEquiv ρ.primitiveGenerator τ.primitiveGenerator ≠ 0) : ρ ≠ τ := by
  rintro rfl
  exact hd (b.detDualEquiv_self _)

/-- The first and third rays are distinct if both successive determinants are one. -/
theorem _root_.Module.Basis.ray_neighbors_ne_of_det (b : Module.Basis (Fin 2) ℤ N)
    {ρ τ υ : Φ.Ray}
    (h : b.detDualEquiv ρ.primitiveGenerator τ.primitiveGenerator = 1)
    (h' : b.detDualEquiv τ.primitiveGenerator υ.primitiveGenerator = 1) : ρ ≠ υ := by
  rintro rfl
  rw [b.detDualEquiv_swap, h] at h'
  omega

/-- In rank two, a surjective character vanishing on a ray generates its integral annihilator. -/
theorem Ray.exists_zsmul_eq_of_apply_primitiveGenerator_eq_zero (ρ : Φ.Ray)
    (hdim : Module.finrank ℤ N = 2) {m : N →+ ℤ} (hm : m ρ.primitiveGenerator = 0)
    (hprim : Function.Surjective m) {a : N →+ ℤ} (ha : a ρ.primitiveGenerator = 0) :
    ∃ n : ℤ, n • m = a := by
  let := Φ.lattice.free
  let := Φ.lattice.finite
  obtain ⟨k, b, j, hj⟩ := ρ.isPrimitiveGenerator.isPrimitive.exists_basis
  have hk : k = 2 := by simpa using (Module.finrank_eq_card_basis b).symm.trans hdim
  subst k
  let c := b.reindex (Equiv.swap j 0)
  have hc : c 0 = ρ.primitiveGenerator := by
    simpa [c, Module.Basis.reindex_apply] using hj
  have heval (f : N →+ ℤ) (hf : f ρ.primitiveGenerator = 0) (x : N) :
      f x = c.repr x 1 * f (c 1) := by
    conv_lhs => rw [← c.sum_repr x]
    rw [map_sum, Fin.sum_univ_two]
    simp [hc, hf]
  obtain ⟨x, hx⟩ := hprim 1
  have hmul : c.repr x 1 * m (c 1) = 1 := (heval m hm x).symm.trans hx
  refine ⟨a x, AddMonoidHom.toIntLinearMap_injective (c.ext fun l ↦ ?_)⟩
  fin_cases l
  · simp [hc, ha, hm]
  · simp only [Fin.mk_one, AddMonoidHom.coe_toIntLinearMap, smul_apply, smul_eq_mul]
    rw [heval a ha x, mul_right_comm, hmul, one_mul]

/-- A primitive vector with determinant pairing zero against the ray generator is the generator
or its negative. -/
theorem Ray.eq_or_eq_neg_of_detDualEquiv_eq_zero (ρ : Φ.Ray) (b : Module.Basis (Fin 2) ℤ N)
    {v : N} (hprim : IsPrimitive v) (h : b.detDualEquiv v ρ.primitiveGenerator = 0) :
    v = ρ.primitiveGenerator ∨ v = -ρ.primitiveGenerator := by
  let u := ρ.primitiveGenerator
  obtain ⟨n, hn⟩ := ρ.exists_zsmul_eq_of_apply_primitiveGenerator_eq_zero
    (by simpa using Module.finrank_eq_card_basis b) (m := (b.detDualEquiv u).toAddMonoidHom)
    (a := (b.detDualEquiv v).toAddMonoidHom) (b.detDualEquiv_self u)
    (b.surjective_detDualEquiv_of_isPrimitive ρ.isPrimitiveGenerator.isPrimitive) h
  have hvn : n • u = v := by
    apply b.detDualEquiv.injective
    ext x
    simpa only [map_zsmul, LinearMap.smul_apply, smul_apply,
      LinearMap.toAddMonoidHom_coe] using DFunLike.congr_fun hn x
  obtain ⟨f, hf⟩ := isPrimitive_def.mp hprim
  have hunit : IsUnit n :=
    isUnit_iff_dvd_one.mpr ⟨f u, by simpa [← hvn] using hf.symm⟩
  rcases Int.isUnit_iff.mp hunit with hn | hn
  · exact Or.inl (by simpa [u, hn] using hvn.symm)
  · exact Or.inr (by simpa [u, hn] using hvn.symm)

end TauCeti.Toric.Fan
