/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.OrzechProperty

/-! # Invariant submodules with finite quotient over an Orzech ring -/

public section

namespace Submodule

/-- If an endomorphism maps P onto itself and preserves Q inside P,
surjectivity descends to Q if every surjective endomorphism of P/Q is injective. -/
theorem map_eq_self_of_injective_of_surjective_subquotient {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} {P Q : Submodule R M}
    (hinj : ∀ f : Module.End R (P.Subquotient Q), Function.Surjective f → Function.Injective f)
    (hle : Q ≤ P) (hQ : Q ≤ Q.comap T)
    (hP : P.map T = P) : Q.map T = Q := by
  have hp := map_le_iff_le_comap.mp hP.le
  have hs : Function.Surjective (Subquotient.map T hp hQ) :=
    (Subquotient.map_surjective_iff ..).mpr (hP.ge.trans le_sup_left)
  have hi := (Subquotient.map_injective_iff ..).mp
    (hinj _ hs)
  refine le_antisymm (map_le_iff_le_comap.mpr hQ) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hP.ge (hle hx)
  exact ⟨y, hi ⟨hy, hx⟩, rfl⟩

/-- If an endomorphism maps P onto itself and preserves Q inside P,
surjectivity descends to Q whenever P/Q is finite over an Orzech ring. -/
theorem map_eq_self_of_finite_subquotient {R M : Type*} [Ring R] [OrzechProperty R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} {P Q : Submodule R M}
    [Module.Finite R (P.Subquotient Q)] (hle : Q ≤ P) (hQ : Q ≤ Q.comap T)
    (hP : P.map T = P) : Q.map T = Q :=
  map_eq_self_of_injective_of_surjective_subquotient
    OrzechProperty.injective_of_surjective_endomorphism hle hQ hP

end Submodule
