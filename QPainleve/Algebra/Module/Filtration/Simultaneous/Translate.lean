/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.IndependentLifts
public import TauCeti.Algebra.Group.Action.Pow

/-! # Translating simultaneous interpolation by a common shift -/

public section

open scoped Pointwise

open Submodule

namespace QPainleve

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {b c d : ι → ℤ}

/-- Translating both ends of a band by the same integer multiple of the
shift vector preserves simultaneous interpolation. -/
theorem surjective_simultaneous_add_zsmul {T : M ≃ₗ[R] M}
    (ht : ∀ i n, (F i n).map T.toLinearMap = F i (n + b i))
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))
    (k : ℤ) :
    Function.Surjective (Subquotient.simultaneous (fun i ↦ F i ((c + k • b) i))
      (fun i ↦ F i ((d + k • b) i))) := by
  have he (i n) : (F i n).map (T ^ k).toLinearMap = F i (n + k • b i) :=
    TauCeti.zpow_smul_eq_add_zsmul (g := T) (c := F i) (ht i) k n
  exact Subquotient.surjective_simultaneous_of_map (T ^ k).toLinearMap
    (fun i ↦ map_le_iff_le_comap.mp (he i (c i)).le)
    (fun i ↦ map_le_iff_le_comap.mp (he i (d i)).le)
    (fun i ↦ (he i (c i)).ge.trans le_sup_left) hl

end QPainleve
