/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Union
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors
import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-!
# Unions of distinct integral residual divisors

In a nested family of Cartier divisors with distinct integral divisors as residual
factors, each divisor is the scheme-theoretic union of its residual divisor and
the next divisor.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {m : ℕ} {E : Fin (m + 1) → X.IdealSheafData}

variable (hc : ∀ i, (E i).IsEffectiveCartier) (hm : Monotone E)
    (hi : ∀ i, IsIntegral (residualFactors E i).subscheme)
    (hinj : Function.Injective (residualFactors E))

include hc hm hi hinj

/-- The next divisor does not contain the residual divisor of the current step. -/
theorem not_le_residualFactors_castSucc (j : Fin m) :
    ¬ E j.succ ≤ residualFactors E j.castSucc := by
  have := hi j.castSucc
  have hC := isEffectiveCartier_residualFactors hc hm
  rw [← prod_Ici_residualFactors hm (fun l ↦ (hc l.succ).locallyPrincipal) j.succ,
    le_iff_subschemeι_genericPoint_mem_support, support_finset_prod]
  change _ ∉ (↑((Finset.Ici j.succ).sup fun i ↦ (residualFactors E i).support) : Set X)
  rw [TopologicalSpace.Closeds.coe_finset_sup, Finset.sup_eq_iSup]
  intro h
  obtain ⟨i, hmem, hp⟩ := Set.mem_iUnion₂.mp h
  have := hi i
  have hl := ((residualFactors E j.castSucc).le_iff_subschemeι_genericPoint_mem_support
    (residualFactors E i)).mpr hp
  exact (j.castSucc_lt_succ.trans_le (Finset.mem_Ici.mp hmem)).ne'
    (hinj ((hC i).eq_of_le_of_isIntegral (hC _).locallyPrincipal hl))

/-- Each divisor is the scheme-theoretic union of its residual divisor and the next divisor. -/
theorem eq_residualFactors_inf_succ (j : Fin m) :
    E j.castSucc = residualFactors E j.castSucc ⊓ E j.succ := by
  have := hi j.castSucc
  have h := (hc j.succ).comap_subschemeι_of_not_le
    (not_le_residualFactors_castSucc hc hm hi hinj j)
  rw [← (hc j.succ).mul_eq_inf_of_comap h, residualFactors_castSucc]
  exact eq_colon_mul _ _ (hc _).locallyPrincipal (hm j.castSucc_lt_succ.le)

end AlgebraicGeometry.Scheme.IdealSheafData
