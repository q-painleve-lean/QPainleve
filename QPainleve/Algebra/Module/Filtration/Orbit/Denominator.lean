/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Orbit.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Cancellation of split denominators on a shifted filtration -/

public section

open Polynomial

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {D : Module.End R M} {P : ℤ → Submodule R M} {b : ℤ}

/-- A split polynomial with invertible roots acts injectively at a nonzero
shift. Neither distinctness nor pairwise separation of its roots is needed. -/
theorem injective_aeval_prod_X_sub_C_of_shift
    (hd : ∀ s x, D x ∈ P (s + b) ↔ x ∈ P s) (ha : Antitone P)
    (hex : ⨆ s, P s = ⊤) (hs : ⨅ s, P s = ⊥) (hb : b ≠ 0)
    (s : Finset ι) (u : ι → Rˣ) :
    Function.Injective (aeval D (∏ i ∈ s, (X - C (u i : R)))) := by
  refine Finset.prod_induction _ (fun p ↦ Function.Injective (aeval D p)) ?_ ?_ ?_
  · intro p r hp hr
    rw [map_mul]
    exact hp.comp hr
  · rw [map_one]
    exact Function.injective_id
  · intro i _
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact LinearMap.injective_sub_smul_of_shift hd ha hex hs hb (u i)

end Module.End
