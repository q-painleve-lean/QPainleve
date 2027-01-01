/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Simultaneous lifting along a family of quotient maps -/

public section

open LinearMap Function

namespace Submodule

variable {ι R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    (P : ι → Submodule R W)

local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

/-- Each row may be prescribed by an independent representative.
Surjectivity means that one representative works for all rows. -/
theorem surjective_pi_mkQ_iff_exists_sub_mem :
    Surjective Δ ↔ ∀ x : ι → W, ∃ y : W, ∀ i, x i - y ∈ P i := by
  have h := Surjective.piMap (f := fun i ↦ ⇑(P i).mkQ) fun i ↦ (P i).mkQ_surjective
  rw [Surjective, h.forall]
  simp only [eq_comm (a := Δ _), funext_iff, LinearMap.pi_apply, Pi.map_apply, mkQ_apply,
    Submodule.Quotient.eq]

/-- Above a family admitting simultaneous lifts, the intersection remembers
the order of every row. The two families may cross. -/
theorem iInf_le_iInf_iff_of_surjective_pi_mkQ (h : Surjective Δ)
    {A B : ι → Submodule R W} (ha : P ≤ A) (hb : P ≤ B) :
    (⨅ i, A i) ≤ (⨅ i, B i) ↔ A ≤ B := by
  classical
  refine ⟨fun hle i x hx ↦ ?_, fun h ↦ iInf_mono h⟩
  obtain ⟨y, hy⟩ := (surjective_pi_mkQ_iff_exists_sub_mem P).mp h
    (fun j ↦ if j = i then x else 0)
  have hi : x - y ∈ P i := by simpa using hy i
  have hm : y ∈ ⨅ j, A j := by
    refine (mem_iInf _).mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simpa using (A i).sub_mem hx (ha i hi)
    · exact ha j (by simpa [hj] using hy j)
  simpa using (B i).add_mem (hb i hi) ((mem_iInf _).mp (hle hm) i)

end Submodule
