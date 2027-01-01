/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Primitive
import QPainleve.LinearAlgebra.Dual.HalfSpace
import TauCeti.LinearAlgebra.Dual.Divisibility

/-! # A primitive integral character transverse to a finite family -/

public section

open TauCeti Submodule.IsPrincipal

namespace Module.Dual

/-- A nonzero integer-valued functional is a multiple of a primitive
one, without any freeness assumption on its source. -/
theorem exists_eq_smul_isPrimitive {M : Type*} [AddCommGroup M] {x : Dual ℤ M}
    (hx : x ≠ 0) : ∃ (d : ℤ) (y : Dual ℤ M), IsPrimitive y ∧ x = d • y := by
  let d := generator (LinearMap.range x)
  have hd : d ≠ 0 := mt (eq_bot_iff_generator_eq_zero _).mpr (mt LinearMap.range_eq_bot.mp hx)
  obtain ⟨y, hy⟩ := LinearMap.exists_smul_eq_of_forall_dvd (f := x)
    (isRegular_iff_ne_zero.mpr hd).left fun m ↦
      (mem_iff_generator_dvd _).mp (x.mem_range_self m)
  refine ⟨d, y, isPrimitive_iff_exists_apply_eq_one.mpr ?_, hy.symm⟩
  obtain ⟨m, hm⟩ := generator_mem (LinearMap.range x)
  refine ⟨m, mul_left_cancel₀ hd ?_⟩
  rw [mul_one]
  exact (DFunLike.congr_fun hy m).trans hm

/-- One primitive character is nonzero on every member of any finite
family of nonzero vectors. This also covers the empty family. -/
theorem exists_isPrimitive_forall_apply_ne_zero {ι M : Type*} [Finite ι] [AddCommGroup M]
    [Nontrivial M] [Module.Projective ℤ M] {v : ι → M} (hv : ∀ i, v i ≠ 0) :
    ∃ x : Dual ℤ M, IsPrimitive x ∧ ∀ i, x (v i) ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let w : Option ι → M := (Option.elim · m v)
  have hw : ∀ i, w i ≠ 0
    | none => hm
    | some i => hv i
  obtain ⟨x, hx⟩ := exists_forall_apply_ne_zero_of_projective ℤ hw
  obtain ⟨d, y, hy, rfl⟩ := exists_eq_smul_isPrimitive
    (show x ≠ 0 from fun h ↦ hx none (by rw [h]; rfl))
  refine ⟨y, hy, fun i h ↦ hx (some i) ?_⟩
  change d • y (v i) = 0
  rw [h, smul_zero]

end Module.Dual
