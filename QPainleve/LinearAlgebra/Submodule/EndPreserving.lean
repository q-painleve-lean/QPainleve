/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.Preserving

/-! # Submodules over an algebra of operators -/

public section

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- View an invariant submodule over the acting algebra. The carrier
and additive structure are unchanged, including in quotient constructions. -/
@[expose] def ofEndPreserving (P : Submodule R M) {E : Subalgebra R (Module.End R M)}
    (h : E ≤ P.endPreserving R) : Submodule E M where
  __ := P.toAddSubmonoid
  smul_mem' a _ hx := (Submodule.mem_endPreserving R).mp (h a.property) _ hx

variable {P : Submodule R M} {E : Subalgebra R (Module.End R M)} (h : E ≤ P.endPreserving R)

@[simp] theorem mem_ofEndPreserving {x : M} : x ∈ P.ofEndPreserving h ↔ x ∈ P := Iff.rfl

@[simp] theorem restrictScalars_ofEndPreserving :
    (P.ofEndPreserving h).restrictScalars R = P := rfl

end Submodule
