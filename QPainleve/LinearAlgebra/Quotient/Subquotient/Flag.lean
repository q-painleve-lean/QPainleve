/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-! # Finiteness and projectivity along a finite flag -/

public section

open Submodule

namespace Monotone

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {n : ℕ}
    {F : Fin (n + 1) → Submodule A M} (hm : Monotone F) {R : Type*}

include hm

/-- Finite generation propagates up the flag from the first stage
when all successive quotients are finite over the base ring. -/
theorem finite_of_flag [Ring R] [SMul R A] [Module R M] [IsScalarTower R A M]
    (h₀ : Module.Finite R (F 0))
    (hf : ∀ i : Fin n, Module.Finite R ((F i.succ).Subquotient (F i.castSucc)))
    (j : Fin (n + 1)) : Module.Finite R (F j) := by
  induction j using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    let L := (F i.castSucc).comap (F i.succ).subtype
    have : Module.Finite R (L.restrictScalars R) :=
      .equiv ((comapSubtypeEquivOfLe (hm i.castSucc_le_succ)).symm.restrictScalars R)
    have : Module.Finite R ((F i.succ) ⧸ L.restrictScalars R) := hf i
    exact .of_submodule_quotient (L.restrictScalars R)

/-- Projectivity of the quotient by the last stage propagates down a flag
with projective successive quotients, without any finiteness hypothesis. -/
theorem projective_quotient_of_flag [Semiring R] [SMul R A] [Module R M] [IsScalarTower R A M]
    (hl : Module.Projective R (M ⧸ F (Fin.last n)))
    (hp : ∀ i : Fin n, Module.Projective R ((F i.succ).Subquotient (F i.castSucc)))
    (j : Fin (n + 1)) : Module.Projective R (M ⧸ F j) := by
  induction j using Fin.reverseInduction with
  | last => exact hl
  | cast i ih =>
    have : Module.Projective R ((⊤ : Submodule A M).Subquotient (F i.succ)) :=
      .of_equiv ((subquotientEquivOfEqTop _ rfl).symm.restrictScalars R)
    have := hp i
    have := projective_subquotient_trans (R := R) le_top (hm i.castSucc_le_succ)
    exact .of_equiv ((subquotientEquivOfEqTop _ rfl).restrictScalars R)

end Monotone
