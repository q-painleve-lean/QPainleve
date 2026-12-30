/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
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

/-- A subscheme is the union of a locally principal subscheme and its integral
residual when the former does not contain the residual. -/
theorem eq_colon_inf_of_not_le (I J : X.IdealSheafData)
    (hJ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), J.ideal U = Ideal.span {a}) (hle : I ≤ J)
    [IsIntegral (I.colon J).subscheme] (hn : ¬ J ≤ I.colon J) :
    I = I.colon J ⊓ J := by
  rw [inf_eq_colon_mul _ _ hJ, colon_eq_self_of_not_le _ _ hn]
  exact eq_colon_mul _ _ hJ hle

variable (hc : ∀ i, (E i).IsEffectiveCartier) (hm : Monotone E)
    (j : Fin m) (hi : ∀ i, j.castSucc ≤ i → IsIntegral (residualFactors E i).subscheme)
    (hinj : ∀ i, j.castSucc < i → residualFactors E i ≠ residualFactors E j.castSucc)

include hc hm hi hinj in
/-- The next divisor does not contain the residual divisor of the current step. -/
theorem not_le_residualFactors_castSucc :
    ¬ E j.succ ≤ residualFactors E j.castSucc := by
  have := hi j.castSucc le_rfl
  have hC := isEffectiveCartier_residualFactors hc hm
  rw [← prod_Ici_residualFactors hm (fun l ↦ (hc l.succ).locallyPrincipal) j.succ,
    le_iff_subschemeι_genericPoint_mem_support, support_finset_prod]
  change _ ∉ (↑((Finset.Ici j.succ).sup fun i ↦ (residualFactors E i).support) : Set X)
  rw [TopologicalSpace.Closeds.coe_finset_sup, Finset.sup_eq_iSup]
  intro h
  obtain ⟨i, hmem, hp⟩ := Set.mem_iUnion₂.mp h
  have hlt := j.castSucc_lt_succ.trans_le (Finset.mem_Ici.mp hmem)
  have := hi i hlt.le
  have hl := ((residualFactors E j.castSucc).le_iff_subschemeι_genericPoint_mem_support
    (residualFactors E i)).mpr hp
  exact hinj i hlt ((hC i).eq_of_le_of_isIntegral (hC _).locallyPrincipal hl)

/-- At a proper gluing, the current divisor is the union of its integral residual
and the next divisor. Only the next ideal needs to be locally principal. -/
theorem eq_residualFactors_inf_succ (j : Fin m)
    (hp : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), (E j.succ).ideal U = Ideal.span {a})
    (hle : E j.castSucc ≤ E j.succ) [hi' : IsIntegral (residualFactors E j.castSucc).subscheme]
    (hn : ¬ E j.succ ≤ residualFactors E j.castSucc) :
    E j.castSucc = residualFactors E j.castSucc ⊓ E j.succ := by
  rw [residualFactors_castSucc] at hi' hn ⊢
  exact eq_colon_inf_of_not_le _ _ hp hle hn

end AlgebraicGeometry.Scheme.IdealSheafData
