/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Coprime.Equations
public import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Derivative

/-!
# The value of the pole section away from its pole

For a plane equation `f(x,Z)` through `(ξ,w)`, the two divided differences
give compatible equations for the value of the pole section. Together
they determine it over the complement of the point, including over rings
where neither coordinate difference is invertible globally.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Spectral

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R[X][X]) (ξ w : R)

/-- Divided difference in the base variable after setting the fibre variable to `w`. -/
def baseQuotient : R[X] := f.eval (C w) /ₘ (X - C ξ)

/-- Divided difference in the fibre variable at `w`. -/
def polar : R[X][X] := f /ₘ (X - C (C w))

theorem baseQuotient_eq : baseQuotient f ξ w = f.eval (C w) /ₘ (X - C ξ) := by rfl

theorem polar_eq : polar f w = f /ₘ (X - C (C w)) := by rfl

/-- The divided difference in the base variable evaluates to the derivative at its centre. -/
@[simp] theorem eval_baseQuotient :
    (baseQuotient f ξ w).eval ξ = (f.eval (C w)).derivative.eval ξ := by
  simp [baseQuotient_eq]

/-- At the centre of the fibre difference the polar is the fibre derivative. -/
@[simp] theorem eval_polar :
    (polar f w).eval (C w) = f.derivative.eval (C w) := by
  simp [polar_eq]

/-- The polar relation is polynomial even on the fibre `Z = w`. -/
theorem mul_polar : (X - C (C w)) * polar f w = f - C (f.eval (C w)) := by
  rw [polar_eq, X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval]

/-- At a point of the curve the division in the base is exact. -/
theorem mul_baseQuotient (hp : (f.eval (C w)).eval ξ = 0) :
    (X - C ξ) * baseQuotient f ξ w = f.eval (C w) := by
  rw [baseQuotient_eq, mul_divByMonic_eq_iff_isRoot]
  exact hp

/-- Both generators of the point ideal multiply the pole section into the
coordinate algebra. This predicate expresses the two equations after evaluation. -/
@[mk_iff isPoleValue_iff] structure IsPoleValue (φ : R[X] →+* S) (z g : S) : Prop where
  /-- Multiplication by the base difference gives the polar. -/
  base : φ (X - C ξ) * g = (polar f w).eval₂ φ z
  /-- Multiplication by the fibre difference gives the negative base quotient. -/
  fiber : (z - φ (C w)) * g = -φ (baseQuotient f ξ w)

variable {f ξ w} {φ : R[X] →+* S} {z g : S}

/-- The two equations persist under arbitrary specialization. -/
theorem IsPoleValue.map (h : IsPoleValue f ξ w φ z g) (ψ : S →+* T) :
    IsPoleValue f ξ w (ψ.comp φ) (ψ z) (ψ g) := by
  constructor
  · simpa only [RingHom.comp_apply, map_mul, hom_eval₂] using congrArg ψ h.base
  · simpa only [RingHom.comp_apply, map_mul, map_sub, map_neg] using congrArg ψ h.fiber

/-- The defining equation is the sum of the two differences times the
generators of the point ideal. -/
theorem eval₂_decomposition (hp : (f.eval (C w)).eval ξ = 0) (φ : R[X] →+* S) (z : S) :
    f.eval₂ φ z = (z - φ (C w)) * (polar f w).eval₂ φ z + φ (X - C ξ) *
      φ (baseQuotient f ξ w) := by
  have h := congrArg (eval₂ φ z) (mul_polar f w)
  rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_sub, eval₂_C] at h
  rw [← map_mul, mul_baseQuotient f ξ w hp, h, sub_add_cancel]

/-- On the complement of the point, incidence is equivalent to existence of
a unique value. This applies when the differences generate the unit ideal. -/
theorem existsUnique_poleValue_iff (hp : (f.eval (C w)).eval ξ = 0)
    (h : IsCoprime (φ (X - C ξ)) (z - φ (C w))) :
    (∃! g, IsPoleValue f ξ w φ z g) ↔ f.eval₂ φ z = 0 := by
  simp_rw [isPoleValue_iff]
  rw [h.existsUnique_mul_eq_pair_iff, eval₂_decomposition hp, mul_neg,
    eq_comm (a := -_), eq_neg_iff_add_eq_zero]

/-- When the first difference is regular, we can evaluate using
the polar alone. -/
theorem poleValue_iff_base (hp : (f.eval (C w)).eval ξ = 0) (hz : f.eval₂ φ z = 0)
    (h : IsLeftRegular (φ (X - C ξ))) :
    IsPoleValue f ξ w φ z g ↔ φ (X - C ξ) * g = (polar f w).eval₂ φ z := by
  refine ⟨fun H ↦ H.base, fun H ↦ ⟨H, h ?_⟩⟩
  dsimp only
  rw [mul_left_comm, H, mul_neg, eq_neg_iff_add_eq_zero, ← eval₂_decomposition hp, hz]

/-- If the second difference is regular, the base quotient computes the value
even when the two base coordinates coincide. -/
theorem poleValue_iff_fiber (hp : (f.eval (C w)).eval ξ = 0) (hz : f.eval₂ φ z = 0)
    (h : IsLeftRegular (z - φ (C w))) :
    IsPoleValue f ξ w φ z g ↔ (z - φ (C w)) * g = -φ (baseQuotient f ξ w) := by
  refine ⟨fun H ↦ H.fiber, fun H ↦ ⟨h ?_, H⟩⟩
  dsimp only
  rw [mul_left_comm, H, mul_neg, eq_comm, eq_neg_iff_add_eq_zero, ← eval₂_decomposition hp, hz]

/-- When the base coordinates agree, evaluation reduces to the derivative in
the base variable. A separated fibre coordinate still determines the value. -/
theorem poleValue_same_base_iff (hp : (f.eval (C w)).eval ξ = 0)
    {z g : R} (hz : f.eval₂ (evalRingHom ξ) z = 0) (h : IsLeftRegular (z - w)) :
    IsPoleValue f ξ w (evalRingHom ξ) z g ↔
      (z - w) * g = -(f.eval (C w)).derivative.eval ξ := by
  rw [poleValue_iff_fiber hp hz (by simpa using h)]
  simp [baseQuotient_eq]

/-- At the identical point both equations lose their multiplier.
They hold for every proposed value precisely when both partial derivatives vanish. -/
@[simp] theorem poleValue_self_iff (g : R) :
    IsPoleValue f ξ w (evalRingHom ξ) w g ↔
      (f.derivative.eval (C w)).eval ξ = 0 ∧ (f.eval (C w)).derivative.eval ξ = 0 := by
  have he : (polar f w).eval₂ (evalRingHom ξ) w = (f.derivative.eval (C w)).eval ξ := by
    simpa using (eval₂_at_apply (p := polar f w) (evalRingHom ξ) (C w))
  constructor
  · intro h
    exact ⟨by simpa [he] using h.base.symm, by simpa using h.fiber.symm⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by simp [he, hx], by simp [hy]⟩

end QPainleve.ToricQConnection.Spectral
