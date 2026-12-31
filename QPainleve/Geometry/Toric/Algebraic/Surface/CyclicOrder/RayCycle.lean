/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.Basic
public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle

/-!
# Ray cycles of complete regular rank-two fans

A positively oriented cyclic ray numbering of a complete regular rank-two fan packages directly as
a `TauCeti.Toric.RayCycle` for the basis determinant `b.det`, making Tau Ceti's toric surface
intersection theory and boundary-orthogonal coordinates immediately available on the fan.

## Main declarations

* `TauCeti.Toric.Fan.rayCycleOfCyclicRays`: builds a `TauCeti.Toric.RayCycle` from a positively
  oriented cyclic ray numbering of a fan.
* `TauCeti.Toric.Fan.exists_rayCycle`: every complete regular rank-two fan admits a `RayCycle`
  bijecting onto its rays with consecutive rays sharing a cone.
-/

public section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package a positively oriented cyclic numbering of the rays of a rank-two fan as a
`TauCeti.Toric.RayCycle` with respect to the basis determinant `b.det`. -/
noncomputable def rayCycleOfCyclicRays (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1) :
    RayCycle b.det n (ZMod n) where
  ray j := (u j).primitiveGenerator
  det_succ j := by
    rw [← b.detDualEquiv_apply, vadd_eq_add, add_comm]
    exact hu j

@[simp]
theorem rayCycleOfCyclicRays_apply (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1)
    (j : ZMod n) :
    rayCycleOfCyclicRays b u hu j = (u j).primitiveGenerator := (rfl)

/-- Every complete regular rank-two fan admits a `TauCeti.Toric.RayCycle` whose vectors are the
primitive ray generators of `Φ` in counterclockwise cyclic order, with consecutive rays spanning
a cone of `Φ`. -/
theorem exists_rayCycle (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) :
    ∃ (n : ℕ) (_ : NeZero n) (u : ZMod n ≃ Φ.Ray) (c : RayCycle b.det n (ZMod n)),
      (∀ j, c j = (u j).primitiveGenerator) ∧
      ∀ j, ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ := by
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  exact ⟨n, hn, u, rayCycleOfCyclicRays b u (fun j ↦ (hu j).1), fun _ ↦ rfl, fun j ↦ (hu j).2⟩

end TauCeti.Toric.Fan
