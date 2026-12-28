/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.TwistedFiber
public import QPainleve.Algebra.Module.Filtration.Intersection
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Joint separation from a finite intersection and twisted translations

The common tail is invariant because each translation permutes the
indices on every filtration. Only one simultaneous bound is required
to have a Noetherian intersection. Neither exhaustivity nor separation
of the individual filtrations is used.
-/

public section

namespace Submodule

section Translation

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ι → ℤ → Submodule R M} {T : Module.End R M} {d : ι → ℤ}

/-- An automorphism shifting each family by its own degree maps their
common intersection onto itself. -/
theorem map_iInf_iInf_eq_of_shift (ht : Function.Bijective T)
    (h : ∀ i j, (F i j).map T = F i (j + d i)) :
    (⨅ i, ⨅ j, F i j).map T = ⨅ i, ⨅ j, F i j := by
  let e := orderIsoMapComap (LinearEquiv.ofBijective T ht)
  refine (e.map_iInf _).trans (iInf_congr fun i ↦ ?_)
  refine (e.map_iInf _).trans ((iInf_congr fun j ↦ h i j).trans ?_)
  exact (Equiv.addRight (d i)).iInf_comp

/-- Forward shifts suffice for invariance of the common tail. -/
theorem iInf_iInf_le_comap_of_shift (h : ∀ i j, (F i j).map T ≤ F i (j + d i)) :
    (⨅ i, ⨅ j, F i j) ≤ (⨅ i, ⨅ j, F i j).comap T := by
  apply map_le_iff_le_comap.mp
  refine le_iInf fun i ↦ le_iInf fun j ↦ ?_
  have H := h i (j - d i)
  rw [sub_add_cancel] at H
  exact le_trans (map_mono (iInf_le_of_le i (iInf_le _ (j - d i)))) H

/-- A single Noetherian bound suffices for finiteness of the common tail. -/
theorem finite_iInf_iInf_of_intersectionStep (l : ι → ℤ)
    [IsNoetherian R (intersectionStep F l)] : Module.Finite R ↥(⨅ i, ⨅ j, F i j) := by
  have hl : (⨅ i, ⨅ j, F i j) ≤ intersectionStep F l :=
    le_intersectionStep_iff F |>.mpr fun i ↦ iInf_le_of_le i (iInf_le _ (l i))
  exact Module.Finite.of_injective _ (inclusion_injective hl)

end Translation

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {B U : Module.End R M} {q : R} {b u : ι → ℤ}

/-- Joint separation over the base ring from a Noetherian intersection
and two twisted commuting translations. -/
theorem iInf_iInf_eq_bot_of_twisted_shifts
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField q))
    (hb : Function.Bijective B) (hu : Function.Bijective U)
    (h : ∀ x, B (U x) = q • U (B x))
    (hB : ∀ i j, (F i j).map B = F i (j + b i))
    (hU : ∀ i j, (F i j).map U = F i (j + u i))
    (l : ι → ℤ) [IsNoetherian R (intersectionStep F l)] :
    (⨅ i, ⨅ j, F i j) = ⊥ := by
  have := finite_iInf_iInf_of_intersectionStep (F := F) l
  exact eq_bot_of_twisted_surjections hq (map_iInf_iInf_eq_of_shift hb hB)
    (map_iInf_iInf_eq_of_shift hu hU) h

end Submodule
