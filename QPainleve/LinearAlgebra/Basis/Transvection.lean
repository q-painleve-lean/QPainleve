/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Elementary basis changes

Adding a multiple of one basis vector to another gives a basis, via a transvection.
-/

public section

namespace Module.Basis

/-- Adding a scalar multiple of one basis vector to a different basis vector gives a basis. -/
theorem exists_eq_update_add_smul {ι R M : Type*} [DecidableEq ι] [Ring R]
    [AddCommGroup M] [Module R M] (b : Basis ι R M) {i j : ι} (hij : i ≠ j) (r : R) :
    ∃ c : Basis ι R M, (c : ι → M) = Function.update b j (b j + r • b i) := by
  have hzero : b.coord j (r • b i) = 0 := by simp [Basis.coord_apply, hij]
  refine ⟨b.map (LinearEquiv.transvection hzero), funext fun k ↦ ?_⟩
  rcases eq_or_ne k j with rfl | hk
  · simp [LinearMap.transvection.apply]
  · simp [LinearMap.transvection.apply, Basis.coord_apply, hk]

end Module.Basis
