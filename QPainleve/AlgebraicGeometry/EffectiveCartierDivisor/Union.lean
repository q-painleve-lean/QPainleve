/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction

/-!
# Unions with effective Cartier divisors

When a divisor restricts to an effective Cartier divisor on a closed subscheme,
the product of their ideal sheaves defines their scheme-theoretic union.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I J : X.IdealSheafData}

/-- An effective Cartier divisor restricts to an effective Cartier divisor on any
integral closed subscheme that it does not contain. -/
theorem IsEffectiveCartier.comap_subschemeι_of_not_le (hJ : J.IsEffectiveCartier)
    [IsIntegral I.subscheme] (h : ¬ J ≤ I) : (J.comap I.subschemeι).IsEffectiveCartier :=
  hJ.comap_of_isIntegral I.subschemeι (mt (I.le_iff_subschemeι_genericPoint_mem_support J).mpr h)

/-- The product ideal defines the scheme-theoretic union when the divisor remains
Cartier on the closed subscheme. -/
theorem IsEffectiveCartier.mul_eq_inf_of_comap (hJ : J.IsEffectiveCartier)
    (h : (J.comap I.subschemeι).IsEffectiveCartier) : I * J = I ⊓ J := by
  have hc : I.colon J = I := by
    refine le_antisymm ?_ (I.le_colon J)
    have hle : I ⊓ J ≤ I.subschemeι.ker := by rw [ker_subschemeι]; exact inf_le_left
    have he : (I ⊓ J).colon J = I.colon J := by rw [inf_colon, colon_self, inf_top_eq]
    refine le_trans ?_ I.ker_subschemeι.le
    rw [le_ker_iff_comap_eq_bot, ← he, comap_colon _ _ hJ.locallyPrincipal inf_le_right _ h,
      (le_ker_iff_comap_eq_bot _ _).mp hle]
    simpa only [bot_mul] using h.mul_colon_cancel_right ⊥
  rw [inf_eq_colon_mul I J hJ.locallyPrincipal, hc]

end AlgebraicGeometry.Scheme.IdealSheafData
