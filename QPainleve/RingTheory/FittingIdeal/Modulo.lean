/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Weighted
import TauCeti.RingTheory.FittingIdeal.Span

/-! # Two ideals for the full-rank locus modulo an ideal -/

public section

open Module

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (I : Ideal R) (k : ℕ)

/-- Adjoining the relations IM preserves the minors modulo I. -/
theorem minorsIdeal_sup_smul_top_sup :
    (N ⊔ I • (⊤ : Submodule R M)).minorsIdeal k ⊔ I = N.minorsIdeal k ⊔ I :=
  le_antisymm (sup_le (N.minorsIdeal_sup_smul_top_le I k) le_sup_right)
    (sup_le_sup_right (minorsIdeal_mono le_sup_left k) _)

/-- Congruent systems of generators define the same ideal of minors modulo I. -/
theorem _root_.LinearMap.minorsIdeal_range_sup_eq {L : Type*} [AddCommGroup L] [Module R L]
    {f g : L →ₗ[R] M} (h : ∀ x, f x - g x ∈ I • (⊤ : Submodule R M)) :
    (LinearMap.range f).minorsIdeal k ⊔ I = (LinearMap.range g).minorsIdeal k ⊔ I := by
  rw [← minorsIdeal_sup_smul_top_sup, ← minorsIdeal_sup_smul_top_sup (LinearMap.range g)]
  have he : LinearMap.range f ⊔ I • (⊤ : Submodule R M) =
      LinearMap.range g ⊔ I • (⊤ : Submodule R M) := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rintro _ ⟨x, rfl⟩
      exact mem_sup.mpr ⟨_, LinearMap.mem_range_self g x, _, h x, add_sub_cancel _ _⟩
    · rintro _ ⟨x, rfl⟩
      exact mem_sup.mpr ⟨_, LinearMap.mem_range_self f x, _, sub_mem_comm_iff.mp (h x),
        add_sub_cancel _ _⟩
  rw [he]

variable {k}

/-- The weighted ideal and the ideal obtained by imposing I and the
k-minors have the same unit locus. Their scheme structures can differ. -/
theorem minorsIdeal_sup_smul_top_eq_top_iff [Module.Finite R M] [Projective R M]
    (hk : ∀ p, k ≤ rankAtStalk (R := R) M p) :
    (N ⊔ I • (⊤ : Submodule R M)).minorsIdeal k = ⊤ ↔ N.minorsIdeal k ⊔ I = ⊤ := by
  constructor
  · intro h
    exact top_unique (h.ge.trans (N.minorsIdeal_sup_smul_top_le I k))
  · intro h
    have hh : N.minorsIdeal k ⊔ I ^ k = ⊤ := Ideal.sup_pow_eq_top h
    refine top_unique (hh.ge.trans (sup_le (minorsIdeal_mono le_sup_left k) ?_))
    rw [minorsIdeal_sup_smul_top_eq_iSup N I hk]
    exact le_iSup_of_le k (by simp)

end Submodule
