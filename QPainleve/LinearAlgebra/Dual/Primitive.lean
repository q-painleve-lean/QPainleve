/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.LinearAlgebra.Dual.Divisibility

/-! # Primitive characters of integer modules -/

public section

open Module TauCeti Submodule.IsPrincipal

namespace Module.Dual

private theorem exists_eq_smul_of_ne_zero {M : Type*} [AddCommGroup M] {x : Dual ℤ M}
    (hx : x ≠ 0) : ∃ (d : ℤ) (y : Dual ℤ M), (∃ w, y w = 1) ∧ x = d • y := by
  let d := generator (LinearMap.range x)
  have hd : d ≠ 0 := mt (eq_bot_iff_generator_eq_zero _).mpr (mt LinearMap.range_eq_bot.mp hx)
  obtain ⟨y, hy⟩ := LinearMap.exists_smul_eq_of_forall_dvd (f := x)
    (isRegular_iff_ne_zero.mpr hd).left fun m ↦
      (mem_iff_generator_dvd _).mp (x.mem_range_self m)
  refine ⟨d, y, ?_, hy.symm⟩
  obtain ⟨m, hm⟩ := generator_mem (LinearMap.range x)
  refine ⟨m, mul_left_cancel₀ hd ?_⟩
  rw [mul_one]
  exact (DFunLike.congr_fun hy m).trans hm

/-- A character of an integer module is primitive exactly when it takes the value one. -/
theorem isPrimitive_iff_exists_apply_eq_one {M : Type*} [AddCommGroup M]
    {x : Dual ℤ M} : IsPrimitive x ↔ ∃ w, x w = 1 := by
  constructor
  · intro hx
    obtain ⟨d, y, ⟨w, hw⟩, rfl⟩ := exists_eq_smul_of_ne_zero hx.ne_zero
    obtain ⟨f, hf⟩ := isPrimitive_def.mp hx
    refine ⟨f y • w, ?_⟩
    rw [map_smul] at hf
    rw [LinearMap.smul_apply, map_smul, hw, smul_eq_mul, smul_eq_mul, mul_one]
    exact hf
  · rintro ⟨w, hw⟩
    exact isPrimitive_def.mpr ⟨Dual.eval ℤ M w, hw⟩

/-- A nonzero integer-valued functional is a multiple of a primitive
one, without any freeness assumption on its source. -/
theorem exists_eq_smul_isPrimitive {M : Type*} [AddCommGroup M] {x : Dual ℤ M}
    (hx : x ≠ 0) : ∃ (d : ℤ) (y : Dual ℤ M), IsPrimitive y ∧ x = d • y := by
  obtain ⟨d, y, hy, h⟩ := exists_eq_smul_of_ne_zero hx
  exact ⟨d, y, isPrimitive_iff_exists_apply_eq_one.mpr hy, h⟩

end Module.Dual
