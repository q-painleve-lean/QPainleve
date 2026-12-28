/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Window
public import QPainleve.Algebra.Module.Filtration.Shift

/-! # The Euler-indexed family of intersections -/

public noncomputable section

open CategoryTheory QPainleve

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T : Scheme.{u}} {I : Type*}

/-- The window conditions at variable Euler constant. -/
def AllWindows [Fintype I] {M : Y.Modules} (e : ℤ) (d : I → ℤ)
    (U : I → ℤ → Subobject M) : Prop :=
  ∀ t : I → ℤ, Window (e - t ⬝ᵥ d) (fun i ↦ U i (t i))

/-- The window test at each multi-index characterizes the numerical conditions. -/
theorem allWindows_iff [Fintype I] {M : Y.Modules} {e : ℤ} {d : I → ℤ}
    {U : I → ℤ → Subobject M} :
    AllWindows e d U ↔ ∀ t : I → ℤ, Window (e - t ⬝ᵥ d) (fun i ↦ U i (t i)) := Iff.rfl

theorem AllWindows.shift_iff [Fintype I] {M : Y.Modules} {U : I → ℤ → Subobject M}
    {d : I → ℤ} {e : ℤ} (h : I → ℤ) :
    AllWindows (e - h ⬝ᵥ d) d (shiftSteps h U) ↔ AllWindows e d U := by
  rw [allWindows_iff, allWindows_iff]
  refine Iff.trans ?_ (Equiv.addRight h).surjective.forall.symm
  simp only [Equiv.coe_addRight, shiftSteps_apply, Pi.add_apply, add_dotProduct, sub_sub,
    add_comm (h ⬝ᵥ d)]

variable {M : Y.Modules}

/-- Base change preserves all the rank conditions at once. -/
theorem AllWindows.baseChange [Fintype I] {e : ℤ} {d : I → ℤ} {U : I → ℤ → Subobject M}
    (h : AllWindows e d U) (f : T ⟶ Y) : AllWindows e d (fun i n ↦ pulled f (U i n)) :=
  allWindows_iff.mpr fun t ↦ (allWindows_iff.mp h t).baseChange f

end AlgebraicGeometry.Scheme.Modules.Filtration
