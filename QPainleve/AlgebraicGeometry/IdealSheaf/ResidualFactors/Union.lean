/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Union
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors
import QPainleve.AlgebraicGeometry.IdealSheaf.Dimension

/-!
# Unions of distinct integral residual curves

In a nested family of Cartier divisors with distinct integral curves as residual
factors, each divisor is the scheme-theoretic union of its residual curve and
the next divisor.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {m : ℕ} {E : Fin (m + 1) → X.IdealSheafData}

variable (hc : ∀ i, (E i).IsEffectiveCartier) (hm : Monotone E)
    (hi : ∀ i, IsIntegral (residualFactors E i).subscheme)
    (hd : ∀ i, topologicalKrullDim (residualFactors E i).subscheme = 1)
    (hinj : Function.Injective (residualFactors E))

include hc hm hi hd hinj

/-- The next divisor does not contain the residual curve of the current step. -/
theorem not_le_residualFactors_castSucc (j : Fin m) :
    ¬ E j.succ ≤ residualFactors E j.castSucc := by
  have := hi j.castSucc
  have hne (i : Fin (m + 1)) (h : j.castSucc < i) :
      ¬ residualFactors E i ≤ residualFactors E j.castSucc := by
    have := hi i
    exact fun hle ↦ h.ne' (hinj (eq_of_le_of_integral_curves (hd i).le (hd _) hle))
  suffices ∀ i, j.castSucc < i → ¬ E i ≤ residualFactors E j.castSucc from
    this _ j.castSucc_lt_succ
  intro i
  induction i using Fin.reverseInduction with
  | last => simpa only [residualFactors_last] using hne (Fin.last m)
  | cast k ih =>
    intro h
    rw [eq_colon_mul _ _ (hc k.succ).locallyPrincipal (hm k.castSucc_lt_succ.le),
      ← residualFactors_castSucc, mul_le_iff_of_isIntegral]
    exact not_or.mpr ⟨hne _ h, ih (h.trans k.castSucc_lt_succ)⟩

/-- Each divisor is the scheme-theoretic union of its residual curve and the next divisor. -/
theorem eq_residualFactors_inf_succ (j : Fin m) :
    E j.castSucc = residualFactors E j.castSucc ⊓ E j.succ := by
  have := hi j.castSucc
  have h := (hc j.succ).comap_subschemeι_of_not_le
    (not_le_residualFactors_castSucc hc hm hi hd hinj j)
  rw [← (hc j.succ).mul_eq_inf_of_comap h, residualFactors_castSucc]
  exact eq_colon_mul _ _ (hc _).locallyPrincipal (hm j.castSucc_lt_succ.le)

end AlgebraicGeometry.Scheme.IdealSheafData
