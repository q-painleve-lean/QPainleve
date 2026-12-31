/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.OrzechProperty

/-! # Surjectivity through subquotients and the Orzech property -/

public section

namespace Submodule

section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {T : M →ₗ[R] N} {P Q : Submodule R M} {P' Q' : Submodule R N}
    (hinj : ∀ f : P.Subquotient Q →ₗ[R] P'.Subquotient Q',
      Function.Surjective f → Function.Injective f)
    (hQ : Q ≤ Q'.comap T) (hP : P.map T = P')

include hinj hQ hP

/-- If surjective maps between the subquotients are injective, a map
taking P onto P' and Q into Q' reflects membership in Q' on P. -/
theorem inf_comap_le_of_injective_of_surjective_subquotient : P ⊓ Q'.comap T ≤ Q := by
  have hp := map_le_iff_le_comap.mp hP.le
  have hs : Function.Surjective (Subquotient.map T hp hQ) :=
    (Subquotient.map_surjective_iff ..).mpr (hP.ge.trans le_sup_left)
  exact (Subquotient.map_injective_iff ..).mp (hinj _ hs)

/-- If every surjection between the subquotients is injective, surjectivity
on the upper terms descends to the lower terms. -/
theorem map_eq_of_injective_of_surjective_subquotient (hle : Q' ≤ P') : Q.map T = Q' := by
  have hi := inf_comap_le_of_injective_of_surjective_subquotient hinj hQ hP
  refine le_antisymm (map_le_iff_le_comap.mpr hQ) ?_
  rw [← inf_eq_right.mpr hle, ← hP, map_inf_eq_map_inf_comap]
  exact map_mono hi

end

/-- If an endomorphism maps P onto itself and preserves Q inside P,
surjectivity descends to Q whenever P/Q is finite over an Orzech ring. -/
theorem map_eq_self_of_finite_subquotient {R M : Type*} [Ring R] [OrzechProperty R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} {P Q : Submodule R M}
    [Module.Finite R (P.Subquotient Q)] (hle : Q ≤ P) (hQ : Q ≤ Q.comap T)
    (hP : P.map T = P) : Q.map T = Q :=
  map_eq_of_injective_of_surjective_subquotient
    OrzechProperty.injective_of_surjective_endomorphism hQ hP hle

end Submodule
