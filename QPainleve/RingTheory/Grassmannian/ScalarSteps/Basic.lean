/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.IsSMulRegular

/-! # Two adjacent scalar quotients of an endomorphism

The ambient module is the interval spanning the two adjacent quotients.
The Grassmannian index is the rank of the **quotient** by the middle step.
-/

public section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s : ℕ}

/-- On the submodule T acts by a and on the quotient it acts by b.
No separation or reducedness hypothesis is imposed. -/
def HasScalarSteps (P : G(s, M; R)) (T : End R M) (a b : R) : Prop :=
  range (T - b • 1) ≤ P.toSubmodule ∧ P.toSubmodule ≤ ker (T - a • 1)

namespace HasScalarSteps

variable {P : G(s, M; R)} {T : End R M} {a b : R}

theorem iff_range_ker :
    P.HasScalarSteps T a b ↔
      range (T - b • 1) ≤ P.toSubmodule ∧ P.toSubmodule ≤ ker (T - a • 1) := by rfl

theorem iff_apply :
    P.HasScalarSteps T a b ↔ (∀ x ∈ P.toSubmodule, T x = a • x) ∧
      ∀ x, T x - b • x ∈ P.toSubmodule := by
  rw [iff_range_ker, and_comm, range_le_iff_comap, eq_top_iff]
  simp [le_iff_mem_imp_mem, LinearMap.mem_ker, sub_eq_zero]

variable (h : P.HasScalarSteps T a b)

include h

theorem quadratic : (T - a • 1) * (T - b • 1) = 0 :=
  range_le_ker_iff.mp (h.1.trans h.2)

theorem range_le_ker : range (T - a • 1) ≤ ker (T - b • 1) := by
  apply range_le_ker_iff.mpr
  change (T - b • 1) * (T - a • 1) = 0
  have hc : Commute (T - b • 1) (T - a • 1) :=
    ((Commute.refl T).sub_right ((Commute.one_right T).smul_right a)).sub_left
      ((Commute.one_left _).smul_left b)
  rw [hc.eq, h.quadratic]

theorem range_eq_of_isUnit (hab : IsUnit (a - b)) :
    range (T - b • 1) = P.toSubmodule := by
  refine le_antisymm h.1 fun x hx ↦ ?_
  have he : (a - b) • x ∈ range (T - b • 1) := by
    refine ⟨x, ?_⟩
    simp [(iff_apply.mp h).1 x hx, sub_smul]
  exact (Submodule.smul_mem_iff_of_isUnit _ hab).mp he

/-- A non-zero-divisor on the quotient suffices for the submodule to be
the full eigenspace. The eigenvalues may agree on special fibres. -/
theorem eq_ker_of_isSMulRegular (hab : IsSMulRegular (M ⧸ P.toSubmodule) (a - b)) :
    P.toSubmodule = ker (T - a • 1) := by
  refine le_antisymm (iff_range_ker.mp h).2 fun x hx ↦ ?_
  have he : T x = a • x := sub_eq_zero.mp (mem_ker.mp hx)
  have hy : (a - b) • x ∈ P.toSubmodule := by
    rw [sub_smul, ← he]
    exact (iff_apply.mp h).2 x
  exact mem_of_isSMulRegular_quotient_of_smul_mem hab hy

/-- Injectivity of the eigenvalue difference on just the proposed target
quotient forces it to be the unique extension. -/
theorem eq_of_isSMulRegular {P' : G(s, M; R)}
    (hab : IsSMulRegular (M ⧸ P'.toSubmodule) (a - b)) (h' : P'.HasScalarSteps T a b) :
    P = P' := by
  apply eq_of_le
  rw [h'.eq_ker_of_isSMulRegular hab]
  exact (iff_range_ker.mp h).2

/-- If the eigenvalue difference is regular on the base, an extension
is unique whenever it exists, without assuming constant rank of T − b. -/
theorem eq_of_isRegular (hab : IsRegular (a - b)) {P' : G(s, M; R)}
    (h' : P'.HasScalarSteps T a b) : P = P' := by
  exact h.eq_of_isSMulRegular hab.isSMulRegular h'

end HasScalarSteps

end Module.Grassmannian
