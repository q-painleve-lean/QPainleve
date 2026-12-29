/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! # The ideal sheaf associated to an ideal of a ring -/

public section

open AlgebraicGeometry CategoryTheory

universe u

open AlgebraicGeometry.Scheme.IdealSheafData

namespace Ideal

variable {R : CommRingCat.{u}} (I : Ideal R)

/-- An affine ideal cuts out the entire underlying space exactly when
each of its elements is nilpotent. -/
theorem support_ofIdealSpec_eq_top_iff :
    (ofIdealSpec I).support = ⊤ ↔ I ≤ _root_.nilradical R := by
  rw [← top_le_iff]
  change _ ↔ (↑I : Set R) ⊆ _root_.nilradical R
  rw [← PrimeSpectrum.zeroLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h p ↦ (mem_support_ofIdealSpec_iff I p).mp (h (show p ∈ ⊤ from trivial)),
    fun h p _ ↦ (mem_support_ofIdealSpec_iff I p).mpr (h p)⟩

@[simp] theorem ofIdealSpec_bot : ofIdealSpec (R := R) ⊥ = ⊥ := by
  simp [ofIdealSpec]

/-- An affine ideal sheaf vanishes exactly when its defining ideal vanishes. -/
@[simp↓]
theorem ofIdealSpec_eq_bot_iff : ofIdealSpec I = ⊥ ↔ I = ⊥ := by
  rw [← ofIdealSpec_bot (R := R), ofIdealSpec_injective.eq_iff]

end Ideal
