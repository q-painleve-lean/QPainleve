/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
import TauCeti.CategoryTheory.Subobject.FactorThru

/-! # Exact invariance of the stages of a scalar flag -/

public section

open CategoryTheory CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag

variable {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ} {b : M ⟶ M}
    {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ} {U V : Subobject M}
    {F : Fin (n + 1) → Subobject M}

/-- If the lower endpoint maps onto itself and the successive scalars
are units, the operator maps each intermediate step onto itself. -/
theorem exists_eq (h : IsScalarFlag b t d U V F) (ht : ∀ i, IsUnit (t i))
    (hu : (Subobject.exists b).obj U = U) (s : Fin (n + 1)) :
    (Subobject.exists b).obj (F s) = F s := by
  induction s using Fin.induction with
  | zero => rwa [h.first]
  | succ i ih =>
    refine le_antisymm ((existsPullbackAdj b).gc.le_iff_le.mpr
      (h.graded_action i).Z_le_pullback) ?_
    have hl := (Subobject.exists b).monotone (h.mono i.castSucc_le_succ)
    rw [ih] at hl
    have hh := factors_of_le _ hl (h.scalar i)
    have hh' := factors_right_of_factors_add _ ((F i.succ).arrow ≫ M.globalSectionsSmul (t i))
      (by rw [← Preadditive.comp_add, sub_add_cancel]
          exact factors_of_exists_le le_rfl) hh
    rw [← globalSectionsSmul_naturality] at hh'
    obtain ⟨r, hr⟩ := ht i
    rw [← hr, factors_comp_iff_of_isSplitEpi] at hh'
    exact le_of_factors hh'

end AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag
