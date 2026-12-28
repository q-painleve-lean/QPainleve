/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Exchange.Basic

/-! # Exchange two adjacent factors without changing the rest of the flag -/

public noncomputable section

open Module Grassmannian Submodule.Subquotient
open scoped Module.Grassmannian

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) {i j : Fin n} (hij : i.succ = j.castSucc)
    (hv : F j.succ ≤ (F j.succ).comap T) (hu : F i.castSucc ≤ (F i.castSucc).comap T)

variable (h : CanExchange (Subquotient.map T hv hu) (c i) (c j) (d i) (d j))

include H hij h

/-- On the exchange locus, the unique change of the middle stage
compatible with transposing the adjacent labels and ranks is the
kernel or image formula in the original module. -/
theorem exchange_iff (Z : Submodule R M) :
    IsScalarFlag T (c ∘ Equiv.swap i j) (d ∘ Equiv.swap i j) Q P (Function.update F i.succ Z) ↔
      Z = exchangeStep T (c i) (c j) (d i) (d j) (F i.castSucc) (F j.succ) := by
  have hf := (isScalarFlag_iff_forall_step.mp H).2.2
  have hg := hf j
  rw [← hij] at hg
  rw [H.update_swap_iff hij, (hf i).exchange_iff hg hv hu h]

/-- Reversing the exchange recovers the original stage. In particular
it also recovers the original stage when the scalars coincide. -/
theorem exchangeStep_reverse :
    exchangeStep T (c j) (c i) (d j) (d i) (F i.castSucc) (F j.succ) = F i.succ := by
  have hf := (isScalarFlag_iff_forall_step.mp H).2.2
  have hg := hf j
  rw [← hij] at hg
  obtain ⟨hl, hr⟩ := ((hf i).exchange_iff hg hv hu h _).mpr rfl
  exact ((hl.exchange_iff hr hv hu h.symm _).mp ⟨hf i, hg⟩).symm

end IsScalarFlag

end Submodule
