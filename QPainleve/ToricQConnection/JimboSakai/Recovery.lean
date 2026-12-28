/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JimboSakai.Coordinates
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the spectra from the quadratic equation

The determinant of the fixed factor is determined by its leading term
and two values away from the moving roots.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai.Parameters

variable {K : Type*} [CommRing K] {p : Parameters K}
    {E L : Matrix (Fin 2) (Fin 2) K} {A : K → Matrix (Fin 2) (Fin 2) K}

/-- The two prescribed constant eigenvalues imply the constraint on parameters. -/
theorem balanced_of_det (hs : IsLeftRegular p.s)
    (hd : ∀ x, (A x).det = p.κ₁ * p.κ₂ * p.moving x * p.fixed x)
    (h₀ : (A 0).det = p.s ^ 2 * (p.θ₁ * p.θ₂)) : p.Balanced := by
  rw [balanced_iff]
  apply hs.pow 2
  rw [hd, moving_def, fixed_def] at h₀
  linear_combination h₀

private theorem fixed_interpolate {w : K} (hw : IsLeftRegular w)
    (h₀ : (factor p.κ₁ p.κ₂ L 0).det = p.κ₁ * p.κ₂ * p.fixed 0)
    (h : (factor p.κ₁ p.κ₂ L w).det = p.κ₁ * p.κ₂ * p.fixed w) (x : K) :
    (factor p.κ₁ p.κ₂ L x).det = p.κ₁ * p.κ₂ * p.fixed x := by
  apply hw
  simp [factor_def, Matrix.det_fin_two, fixed_def] at h₀ h ⊢
  linear_combination x * h + (w - x) * h₀

/-- Recover the fixed determinant and trace from the old matrix. A single
regular test point away from the two moving roots suffices besides zero. -/
theorem spectrum_of_before {w : K} (hw : IsLeftRegular w)
    (hz : IsLeftRegular (p.moving 0)) (hm : IsLeftRegular (p.moving w))
    (ht : E.trace = p.s * (p.a₁ + p.a₂)) (he : E.det = p.s ^ 2 * (p.a₁ * p.a₂))
    (hA : A = before p.κ₁ p.κ₂ E L)
    (hd : ∀ x, (A x).det = p.κ₁ * p.κ₂ * p.moving x * p.fixed x)
    (h₀ : (A 0).trace = p.s * (p.θ₁ + p.θ₂)) : p.Spectrum E L := by
  subst A
  refine ⟨ht, he, ?_, ?_⟩
  · have aux (x : K) (hx : IsLeftRegular (p.moving x)) :
        (factor p.κ₁ p.κ₂ L x).det = p.κ₁ * p.κ₂ * p.fixed x := by
      have hh := hd x
      rw [before_def, Matrix.det_mul, Spectrum.det_left ht he] at hh
      apply hx
      linear_combination hh
    exact fixed_interpolate hw (aux 0 hz) (aux w hm)
  · simpa [before_def, factor_def, neg_eq_iff_eq_neg] using h₀

end QPainleve.ToricQConnection.JimboSakai.Parameters
