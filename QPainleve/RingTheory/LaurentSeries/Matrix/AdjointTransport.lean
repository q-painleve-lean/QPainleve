/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale
import Mathlib.Algebra.Ring.Action.ConjAct

/-! # Rescaling and conjugating Laurent matrices -/

public noncomputable section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- Adjoint transport on local endomorphisms, with the variable
scaled by `q` and the frame changed by `A`. -/
def localAdjointTransport (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ) :
    Matrix n n R⸨X⸩ ≃ₐ[R] Matrix n n R⸨X⸩ := by
  let : SMulCommClass (ConjAct (Matrix n n R⸨X⸩)ˣ) R (Matrix n n R⸨X⸩) :=
    ⟨fun g t Y ↦ by simp [ConjAct.units_smul_def]⟩
  exact (rescale q).mapMatrix.trans
    (MulSemiringAction.toAlgEquiv R _ (ConjAct.toConjAct A⁻¹))

@[simp] theorem localAdjointTransport_apply (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (F : Matrix n n R⸨X⸩) :
    localAdjointTransport q A F = (A⁻¹).val * F.map (rescale q) * A.val := by
  simp [localAdjointTransport, ConjAct.units_smul_def]

/-- Inverse transport changes frame back before undoing the rescaling. -/
@[simp] theorem localAdjointTransport_symm_apply (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (F : Matrix n n R⸨X⸩) :
    (localAdjointTransport q A).symm F = (A.val * F * (A⁻¹).val).map (rescale q⁻¹) := by
  simp [localAdjointTransport, AlgEquiv.mapMatrix_symm, ConjAct.units_smul_def, map_inv,
    AlgEquiv.aut_inv]

end TauCeti.LaurentSeries
