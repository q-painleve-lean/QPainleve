/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.ChargeNorm
public import QPainleve.Geometry.Toric.Fan.Charge

/-!
# The oriented relation norm of a fan marking

The lattice form uses positions from a positive cyclic ray numbering.
The numbering starts at an arbitrary ray. Labels on the same ray share a position.
-/

public noncomputable section

open QPainleve.Toric

namespace TauCeti.Toric.Fan

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} (u : ZMod n ≃ Φ.Ray)
  (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
  (s : ι → Φ.Ray)

local notation "v" => Ray.primitiveGenerator (Phi := Φ) ∘ s
local notation "p" => ZMod.val ∘ Equiv.symm u ∘ s

/-- The geometric norm of a relation, using the determinant-one successor order. -/
def relationNorm [NeZero n] (_hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator
    (u (j + 1)).primitiveGenerator = 1 ∧
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    QuadraticForm ℤ (Fintype.linearCombination ℤ (v)).ker :=
  orderedRelationNorm b (v) (fun j ↦ (⟨(p) j, (u.symm (s j)).val_lt⟩ : Fin n))

/-- Compute a relation norm in the positive cyclic order of the fan. -/
@[simp] theorem relationNorm_apply [NeZero n] (x : (Fintype.linearCombination ℤ (v)).ker) :
    relationNorm b u s hu x = chargeNorm b (v) (p) x.val := by
  rw [relationNorm, orderedRelationNorm_apply]
  exact congrArg (fun Q : QuadraticForm ℤ (ι → ℤ) ↦ Q x.val)
    (chargeNorm_congr b (v) _ (p) fun _ _ _ ↦ Iff.rfl)

end TauCeti.Toric.Fan
