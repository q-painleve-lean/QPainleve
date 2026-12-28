/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-! # Two consequences of index stability -/

public section

open LinearMap Module Function

namespace Submodule

/-- Positive index forces a nonzero common intersection. -/
theorem iInf_ne_bot_of_index_pos {ι K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] {P : ι → Submodule K M}
    (hi : 0 < (LinearMap.pi fun i ↦ mkQ (P i)).index) : ⨅ i, P i ≠ ⊥ := by
  intro h
  have he : Injective (LinearMap.pi fun i ↦ mkQ (P i)) := by
    rw [← ker_eq_bot, ker_pi]
    simpa only [ker_mkQ] using h
  rw [index_of_injective he] at hi
  omega

namespace IsIndexStable

section

variable {ι Λ K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A : Λ → Module.End K M} {P : ι → Submodule K M} {S : Submodule K M}
    (hp : IsIndexStable A P) (hs : ∀ l, S ∈ (A l).invtSubmodule)

include hp hs

/-- For positive ambient index, every nonzero invariant quotient
has a nontrivial intersection of the images of the steps. -/
theorem iInf_map_mkQ_ne_bot
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ mkQ (P i)))]
    (hi : 0 < (LinearMap.pi fun i ↦ mkQ (P i)).index) (ht : S ≠ ⊤) :
    ⨅ i, (P i).map S.mkQ ≠ ⊥ := by
  have := Module.finite_of_finrank_pos (finrank_ker_pos_of_index_pos hi)
  intro h
  by_cases hb : S = ⊥
  · have hh := congrArg (comap S.mkQ) h
    rw [comap_iInf, comap_bot, ker_mkQ] at hh
    simp only [comap_map_eq, ker_mkQ, hb, sup_bot_eq] at hh
    exact iInf_ne_bot_of_index_pos hi hh
  exact iInf_ne_bot_of_index_pos
    (hi.trans_le ((isIndexStable_iff_quotient.mp hp) S hb ht hs).2) h

end

variable {ι Λ K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {A : Λ → Module.End K M} {P : ι → Submodule K M} {S : Submodule K M}
    (hp : IsIndexStable A P) (hs : ∀ l, S ∈ (A l).invtSubmodule)

include hp hs

/-- If the induced diagonal is onto and has a nonzero kernel, an
invariant subspace must be the whole ambient module. -/
theorem eq_top_of_surjective_pi_mkQ
    (hn : S ⊓ (⨅ i, P i) ≠ ⊥)
    (hu : Surjective (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ)) : S = ⊤ := by
  by_contra ht
  have hb : S ≠ ⊥ := fun h ↦ hn (by rw [h, bot_inf_eq])
  obtain ⟨hf, _, hi⟩ := isIndexStable_iff.mp hp S hb ht hs
  rw [diagonalIndex_def, index_of_surjective hu] at hi
  have hk : ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ) ≠ ⊥ := by
    intro he
    rw [ker_pi] at he
    simp only [ker_mkQ, ← comap_iInf] at he
    have := congrArg (map S.subtype) he
    rw [map_comap_eq, range_subtype, map_bot] at this
    exact hn this
  have := Submodule.nontrivial_iff_ne_bot.mpr hk
  exact (not_lt.mpr hi) (by exact_mod_cast finrank_pos)

end IsIndexStable

end Submodule
