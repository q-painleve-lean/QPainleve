/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction

/-! # Integral differences of nested Cartier divisors -/

public section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I J K : X.IdealSheafData}

/-- If subtracting a subdivisor gives an integral scheme, subtracting
any strictly smaller subdivisor instead cannot give an integral scheme. -/
theorem IsEffectiveCartier.isIntegral_colon_iff_eq (hI : I.IsEffectiveCartier)
    (hJ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a : Γ(X, U), J.ideal U = Ideal.span {a})
    (hK : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a : Γ(X, U), K.ideal U = Ideal.span {a})
    (hIJ : I ≤ J) (hJK : J ≤ K) [IsIntegral (I.colon J).subscheme] :
    IsIntegral (I.colon K).subscheme ↔ J = K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ inferInstanceAs (IsIntegral (I.colon J).subscheme)⟩
  have hIK := hIJ.trans hJK
  have hh := hI.colon hK hIK
  have he := hh.eq_of_le_of_isIntegral (hI.colon hJ hIJ).locallyPrincipal
    (colon_mono le_rfl hJK)
  apply hh.mul_left_cancel
  rw [← eq_colon_mul _ _ hK hIK, he, ← eq_colon_mul _ _ hJ hIJ]

end AlgebraicGeometry.Scheme.IdealSheafData
