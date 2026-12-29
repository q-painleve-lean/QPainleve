/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

/-! # The acyclic range for twists on projective space -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Module.Basis

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    {κ : Type*} [Fintype κ] [Nonempty κ] (b : Module.Basis κ R M)

include b

/-- On projective space associated to a nonempty finite basis, all cohomology
of a twist vanishes exactly in the open interval between minus the rank and zero,
provided the coefficient ring is nonzero. -/
theorem forall_subsingleton_cohomology_twistingSheaf_iff [Nontrivial R] (m : ℤ) :
    (∀ q : ℕ, Subsingleton (Cohomology (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) q)) ↔
        -(Fintype.card κ : ℤ) < m ∧ m < 0 := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := κ)).ne'
      rw [hn] at hle
      exact not_nontrivial_iff_subsingleton.mpr (h n)
        (b.nontrivial_cohomology_top_twistingSheaf_of_le_neg_card hn hle)
    · by_contra! hm
      lift m to ℕ using hm
      have := h 0
      obtain ⟨i⟩ := ‹Nonempty κ›
      exact (TauCeti.SymmetricAlgebra.cohomologyZeroTwistingSheafBasis m b).ne_zero
        (Sym.replicate m i) (Subsingleton.elim _ _)
  · rintro ⟨h, hm⟩ (_ | q)
    · have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm b
    · exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt h (Nat.succ_pos q)

end Module.Basis
