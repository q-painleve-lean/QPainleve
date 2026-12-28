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

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ} {b : M ⟶ M}
    {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ} {U V : Subobject M}
    {F : Fin (n + 1) → Subobject M}

/-- An invariant first step and unit scalar actions on successive
quotients force every step to be invariant, even for nonfree quotients. -/
theorem exists_eq_of_scalar_steps (hm : Monotone F) (hf : F 0 = U)
    (hs : ∀ i : Fin n, (F i.castSucc).Factors ((F i.succ).arrow ≫
      (b - M.globalSectionsSmul (t i)))) (ht : ∀ i, IsUnit (t i))
    (hu : (Subobject.exists b).obj U = U) (s : Fin (n + 1)) :
    (Subobject.exists b).obj (F s) = F s := by
  induction s using Fin.induction with
  | zero => rwa [hf]
  | succ i ih =>
    refine le_antisymm ((existsPullbackAdj b).gc.le_iff_le.mpr
      ((TauCeti.SubquotientPresentation.mapsTo_globalSectionsSmul_iff
        (TauCeti.SubquotientPresentation.quotient _ _ (hm i.castSucc_le_succ)) b (t i)).mpr
          (hs i)).Z_le_pullback) ?_
    have hl := (Subobject.exists b).monotone (hm i.castSucc_le_succ)
    rw [ih] at hl
    have hh := factors_of_le _ hl (hs i)
    have hh' := factors_right_of_factors_add _ ((F i.succ).arrow ≫ M.globalSectionsSmul (t i))
      (by rw [← Preadditive.comp_add, sub_add_cancel]
          exact factors_of_exists_le le_rfl) hh
    rw [← globalSectionsSmul_naturality] at hh'
    obtain ⟨r, hr⟩ := ht i
    rw [← hr, factors_comp_iff_of_isSplitEpi] at hh'
    exact le_of_factors hh'

/-- If the lower endpoint maps onto itself and the successive scalars
are units, the operator maps each intermediate step onto itself. -/
theorem IsScalarFlag.exists_eq (h : IsScalarFlag b t d U V F) (ht : ∀ i, IsUnit (t i))
    (hu : (Subobject.exists b).obj U = U) (s : Fin (n + 1)) :
    (Subobject.exists b).obj (F s) = F s :=
  exists_eq_of_scalar_steps h.mono h.first h.scalar ht hu s

end AlgebraicGeometry.Scheme.Modules.Filtration
