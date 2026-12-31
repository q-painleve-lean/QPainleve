/-
Copyright (c) 2026 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.Basic

import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.RankTwo

/-!
# Regular common subdivisions of toric surface fans

Two regular fans in a rank-two lattice with the same support admit a regular common
subdivision, proved via Tau Ceti's rank-two star-subdivision factorization. In particular,
two complete regular surface fans admit a regular common subdivision after transporting
along a fan equivalence.

## Main declarations

* `TauCeti.Toric.Fan.exists_regular_common_subdivision`: regular common subdivision of two
  regular rank-two fans with matching support.
* `TauCeti.Toric.FanEquiv.exists_common_regular_subdivision_of_complete`: regular common
  subdivision of two complete regular surface fans along a fan equivalence.
-/

public section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Two regular fans in a rank-two lattice with the same support admit a regular common
subdivision. In particular, two complete regular surface fans have a complete regular
common subdivision. -/
theorem exists_regular_common_subdivision (Φ Ψ : Fan i)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hN : Module.finrank ℤ N = 2)
    (hs : Φ.support = Ψ.support) :
    ∃ Ω : Fan i, Ω.IsSubdivision Φ ∧ Ω.IsSubdivision Ψ ∧ Ω.IsRegular := by
  obtain ⟨Ω, hrt, hΩΨ⟩ :=
    Fan.exists_reflTransGen_isTwoDimStarSubdivisionStep_isSubdivision hN hΦ hΨ hs
  exact ⟨Ω, Fan.isSubdivision_of_reflTransGen_isTwoDimStarSubdivisionStep hrt, hΩΨ,
    Fan.isRegular_of_reflTransGen_isTwoDimStarSubdivisionStep hrt hΦ⟩

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanEquiv

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ Ω : Fan i} {Ψ : Fan i'}

/-- Two complete regular surface fans admit a regular common subdivision after
transporting the second fan to the lattice of the first via the specified equivalence. -/
theorem exists_common_regular_subdivision_of_complete (e : FanEquiv Ψ Ω)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hcΦ : Φ.IsComplete) (hcΨ : Ψ.IsComplete)
    (b : Module.Basis (Fin 2) ℤ N) :
    ∃ Δ : Fan i, Δ.IsSubdivision Φ ∧ Δ.IsSubdivision Ω ∧ Δ.IsRegular := by
  have hcΩ := e.isComplete_iff.mpr hcΨ
  have hs : Φ.support = Ω.support := by
    ext x
    exact iff_of_true (Φ.mem_support.mpr (Φ.isComplete_iff.mp hcΦ x))
      (Ω.mem_support.mpr (Ω.isComplete_iff.mp hcΩ x))
  exact Φ.exists_regular_common_subdivision Ω hΦ (e.isRegular_iff.mpr hΨ)
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)) hs

end TauCeti.Toric.FanEquiv
