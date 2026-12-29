/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint

/-! # Restriction of effective Cartier divisors to integral closed subschemes -/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I J : X.IdealSheafData}

/-- An effective Cartier divisor restricts to an effective Cartier divisor on any
integral closed subscheme that it does not contain. -/
theorem IsEffectiveCartier.comap_subschemeι_of_not_le (hJ : J.IsEffectiveCartier)
    [IsIntegral I.subscheme] (h : ¬ J ≤ I) : (J.comap I.subschemeι).IsEffectiveCartier :=
  hJ.comap_of_isIntegral I.subschemeι (mt (I.le_iff_subschemeι_genericPoint_mem_support J).mpr h)

end AlgebraicGeometry.Scheme.IdealSheafData
