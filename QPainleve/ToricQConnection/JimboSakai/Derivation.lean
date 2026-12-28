/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.JimboSakai.Laws
public import QPainleve.LinearAlgebra.Matrix.Pencil.Factorization
public import QPainleve.ToricQConnection.JimboSakai.Recovery

/-!
# From a quadratic horizontal pair to q-Painlevé VI

Use the normalized time matrix `E = D / q`. The two old pole equations
recover the factor on the left. The horizontal equation identifies the
other time slice with the rotated product. Thus the scalar equations
follow without solving for the lower-left coefficient or dividing by a
difference of leading eigenvalues.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai.Parameters

variable {K : Type*} [Field K] {p : Parameters K} {c d : Coordinates K}
    {E M N M' N' : Matrix (Fin 2) (Fin 2) K}
    {A B : K → Matrix (Fin 2) (Fin 2) K}

/-- From the two pole equations, the horizontal equation, and spectral and
coordinate data, deduce both scalar equations and the gauge ratio.
The extra test point `w` is used only to recover the fixed determinant
from a pointwise identity over a possibly finite field. -/
theorem evolution {w : K} (hw : w ≠ 0) (hm : p.moving w ≠ 0)
    (hq : p.q ≠ 0)
    (hθ : p.θ₁ * p.θ₂ ≠ 0) (hsep : p.s * p.a₁ ≠ p.s * p.a₂)
    (ht : E.trace = p.s * (p.a₁ + p.a₂)) (he : E.det = p.s ^ 2 * (p.a₁ * p.a₂))
    (hA : ∀ x, A x = x ^ 2 • diagonal ![p.κ₁, p.κ₂] + x • M + N)
    (hB : ∀ x, B x = x ^ 2 • diagonal ![p.κ₁, p.κ₂] + x • M' + N')
    (h₁ : Matrix.adjugate ((p.s * p.a₁) • 1 - E) * A (p.s * p.a₁) = 0)
    (h₂ : Matrix.adjugate ((p.s * p.a₂) • 1 - E) * A (p.s * p.a₂) = 0)
    (hhor : ∀ x, (x • 1 - E) * B x = A x * (x • 1 - p.q • E))
    (hdet : ∀ x, (A x).det = p.κ₁ * p.κ₂ * p.moving x * p.fixed x)
    (h₀ : (A 0).trace = p.s * (p.θ₁ + p.θ₂))
    (h₀' : (A 0).det = p.s ^ 2 * (p.θ₁ * p.θ₂))
    (hc : p.Presents A c) (hd : p.shift.Presents B d)
    (hslope : p.κ₂ * c.W ≠ 0) (hy : p.fixed c.Y ≠ 0)
    (hy' : p.shift.moving d.Y ≠ 0 ∨ p.fixed d.Y ≠ 0)
    (hz' : d.Z - p.b₃ ≠ 0) :
    c.Y * d.Y / (p.a₃ * p.a₄) =
      (d.Z - p.s * p.b₁) * (d.Z - p.s * p.b₂) / ((d.Z - p.b₃) * (d.Z - p.b₄)) ∧
    c.Z * d.Z / (p.b₃ * p.b₄) = p.moving c.Y / p.fixed c.Y ∧
    d.W / c.W = p.b₄ / p.b₃ * ((d.Z - p.b₃) / (d.Z - p.b₄)) := by
  have hs₀ : p.s ≠ 0 := by
    intro h
    exact hsep (by rw [h, zero_mul, zero_mul])
  have hb := balanced_of_det hs₀.isUnit.isRegular.left hdet h₀'
  obtain ⟨⟨hk₀, ha₁, ha₂⟩, _⟩ := hb.factors_ne_zero hθ
  have hk := mul_ne_zero_iff.mpr hk₀
  have hu := mul_ne_zero hs₀ ha₁
  have hv := mul_ne_zero hs₀ ha₂
  have hz : p.moving 0 ≠ 0 := by
    rw [moving_def, zero_sub, zero_sub, neg_mul_neg]
    exact mul_ne_zero hu hv
  have hs := (sub_ne_zero.mpr hsep).isUnit.isRegular.left
  let L := M + E * diagonal ![p.κ₁, p.κ₂]
  have ha : A = before p.κ₁ p.κ₂ E L := by
    rw [eq_mul_linear_of_adjugate_mul_eq_zero (E := E) hs hA
      (by rw [Spectrum.det_left ht he, moving_def, sub_self, zero_mul])
      (by rw [Spectrum.det_left ht he, moving_def, sub_self, mul_zero]) h₁ h₂]
    funext x
    rw [before_def, factor_def]
  have H := spectrum_of_before hw.isUnit.isRegular.left hz.isUnit.isRegular.left
    hm.isUnit.isRegular.left ht he ha hdet h₀
  rw [ha] at hc hhor
  have ha' : B = after p.q p.κ₁ p.κ₂ E L := by
    simp only [before_def, factor_def] at hhor
    rw [eq_mul_linear_of_intertwining (L := L) (F := p.q • E)
      hu.isUnit.isRegular.left hv.isUnit.isRegular.left
      hs hB hhor]
    funext x
    rw [after_def, factor_def]
  rw [ha'] at hd
  have HZ := H.time_coordinate hd (hy'.imp (fun h ↦ h.isUnit.isRegular.right)
    (fun h ↦ (mul_ne_zero hq (mul_ne_zero hk h)).isUnit.isRegular.right))
  have hqκ := mul_ne_zero hq (mul_ne_zero_iff.mp hk).1
  exact ⟨H.first_equation hc hd HZ hb hslope hq hθ hz',
    H.second_equation hc HZ hslope hqκ hy,
    hc.gauge_equation hd HZ hslope hqκ⟩

end QPainleve.ToricQConnection.JimboSakai.Parameters
