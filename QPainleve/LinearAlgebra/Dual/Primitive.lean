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

/-- A character of an integer module is primitive exactly when it takes the value one. -/
theorem Module.Dual.isPrimitive_iff_exists_apply_eq_one {M : Type*} [AddCommGroup M]
    {x : Dual ℤ M} : IsPrimitive x ↔ ∃ w, x w = 1 := by
  constructor
  · intro hx
    have hd : generator (LinearMap.range x) ≠ 0 :=
      mt (eq_bot_iff_generator_eq_zero _).mpr (mt LinearMap.range_eq_bot.mp hx.ne_zero)
    obtain ⟨y, hy⟩ := LinearMap.exists_smul_eq_of_forall_dvd (f := x)
      (isRegular_iff_ne_zero.mpr hd).left fun m ↦
        (mem_iff_generator_dvd _).mp (x.mem_range_self m)
    obtain ⟨f, hf⟩ := isPrimitive_def.mp hx
    rw [← hy, map_smul, smul_eq_mul] at hf
    exact (mem_iff_generator_dvd (LinearMap.range x)).mpr ⟨f y, hf.symm⟩
  · rintro ⟨w, hw⟩
    exact isPrimitive_def.mpr ⟨Dual.eval ℤ M w, hw⟩
