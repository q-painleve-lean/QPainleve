/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Derived

/-! # K-flatness of a filtration diagonal

Only grades below zero or below the requested cut enter the argument.
-/

public section

open CategoryTheory CategoryTheory.Subobject HomologicalComplex
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules}

namespace Filtration

variable {I : Type*} [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (c : I → ℤ) (hg : ∀ i n, n < max 0 (c i) → IsFlatOver
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))) (𝟙 Y))

local notation "cut" c:arg => fun i ↦ P i (c i)
local notation "diag" U:arg => double (quotientDiagonal U) ComplexShape.up_rel_zero_one

include ha he hg in
/-- The diagonal at every cut is K-flat even if the grades are only flat
and have no prescribed ranks. -/
theorem HasLocalDiagonalIndex.isKFlat_double (h : HasLocalDiagonalIndex P d e) :
    CochainComplex.IsKFlat (diag (cut c)) := by
  refine isKFlat_double_quotientDiagonal _ (h.isFlatOver ha he
    (fun i n hn ↦ hg i n (hn.trans_le (le_max_left _ _))) _) fun i ↦ ?_
  exact isFlatOver_cokernel_of_int_grades (ha i) (he i) (c i)
    fun n hn ↦ hg i n (hn.trans_le (le_max_right _ _))

end Filtration

end AlgebraicGeometry.Scheme.Modules
