/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrbitSpan
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Eigenlines in the locally finite part of an invariant subspace -/

public section

open Set Submodule

namespace Module.End

/-- Every eigenvector is locally finite, also on an infinite dimensional space. -/
theorem mem_locallyFiniteSubmodule_of_apply_eq_smul {K V : Type*} [Ring K] [IsNoetherianRing K]
    [AddCommMonoid V] [Module K V] {T : End K V} {v : V} {a : K} (h : T v = a • v) :
    v ∈ T.locallyFiniteSubmodule := by
  apply mem_locallyFiniteSubmodule_of_mapsTo (fg_span_singleton v) _ (mem_span_singleton_self v)
  intro x hx
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hx
  rw [map_smul, h]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {T : End K V}

/-- The locally finite part of an invariant subspace is nonzero precisely
when the subspace contains an eigenline. It suffices to restrict the
operator to the finite span of one forward orbit. -/
theorem inf_locallyFiniteSubmodule_ne_bot_iff [IsAlgClosed K] {H : Submodule K V}
    (hH : MapsTo T H H) :
    H ⊓ T.locallyFiniteSubmodule ≠ ⊥ ↔ ∃ a v, v ∈ H ∧ T.HasEigenvector a v := by
  constructor
  · intro hn
    obtain ⟨x, ⟨hx, hx'⟩, hne⟩ := exists_mem_ne_zero_of_ne_bot hn
    let L := span K (Set.range fun n : ℕ ↦ T^[n] x)
    have hL : L ≤ H := span_le.mpr (by
      rintro _ ⟨n, rfl⟩
      exact hH.iterate n hx)
    have : Nontrivial L := nontrivial_iff_ne_bot.mpr
      (L.ne_bot_iff.mpr ⟨x, subset_span ⟨0, rfl⟩, hne⟩)
    have : FiniteDimensional K L := (mem_locallyFiniteSubmodule T x).mp hx'
    obtain ⟨a, ha⟩ := exists_eigenvalue (T.restrict (mapsTo_span_range_iterate T x))
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    refine ⟨a, v.val, hL v.prop, mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact congrArg Subtype.val hv.apply_eq_smul
    · exact fun hz ↦ hv.2 (Subtype.ext hz)
  · rintro ⟨a, v, hv, he⟩
    exact (Submodule.ne_bot_iff _).mpr
      ⟨v, ⟨hv, mem_locallyFiniteSubmodule_of_apply_eq_smul he.apply_eq_smul⟩, he.2⟩

end Module.End
