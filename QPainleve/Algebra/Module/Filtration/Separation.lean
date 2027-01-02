/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.TwistedCommute.Fiber.Basic
public import QPainleve.Algebra.Module.Filtration.Intersection.Basic

/-!
# Joint separation from a finite intersection and twisted translations

The common tail is invariant because each translation permutes the
indices on every filtration. Only one simultaneous bound is required
to have a Noetherian intersection. Neither exhaustivity nor separation
of the individual filtrations is used.
-/

public section

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {B U : Module.End R M} {q : R} {b u : ι → ℤ}

/-- Joint separation over the base ring from a Noetherian intersection
and two twisted commuting translations. -/
theorem iInf_iInf_eq_bot_of_twisted_shifts
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField q))
    (hb : Function.Bijective B) (hu : Function.Bijective U)
    (h : ∀ x ∈ ⨅ i, ⨅ j, F i j, B (U x) = q • U (B x))
    (hB : ∀ i j, (F i j).map B = F i (j + b i))
    (hU : ∀ i j, (F i j).map U = F i (j + u i))
    (l : ι → ℤ) [IsNoetherian R (intersectionStep F l)] :
    (⨅ i, ⨅ j, F i j) = ⊥ := by
  have := isNoetherian_iInf_iInf_of_intersectionStep (F := F) l
  exact eq_bot_of_twisted_surjections hq (map_iInf_iInf_eq_of_shift hb hB)
    (map_iInf_iInf_eq_of_shift hu hU) h

end Submodule
