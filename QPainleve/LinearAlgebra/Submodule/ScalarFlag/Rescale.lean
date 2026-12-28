/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-! # Common rescaling of an operator and the values on a flag -/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {L : Fin (n + 1) → Submodule R M}

/-- Multiplying an operator by a scalar multiplies all its graded values. -/
theorem IsScalarFlag.smul (h : IsScalarFlag T c d Q P L) (u : R) :
    IsScalarFlag (u • T) (fun i ↦ u * c i) d Q P L := by
  simpa using h.map (T' := u • T) (LinearEquiv.refl R M) (u := u) (fun _ ↦ rfl)

/-- Unit rescaling leaves exactly the same flags. -/
theorem isScalarFlag_smul_iff (u : Rˣ) :
    IsScalarFlag ((u : R) • T) (fun i ↦ (u : R) * c i) d Q P L ↔
      IsScalarFlag T c d Q P L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul u⟩
  simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_smul, one_mul] using h.smul ↑u⁻¹

end Submodule
