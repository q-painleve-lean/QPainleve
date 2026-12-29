/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.Sets.Opens

/-! # Containment and open covers -/

public section

namespace TopologicalSpace.Opens

/-- A set lies in a finite intersection of opens exactly when each open contains it. -/
theorem subset_iInf_iff {I X : Type*} [TopologicalSpace X] [Finite I]
    {s : Set X} {U : I → Opens X} :
    s ⊆ (⨅ i, U i : Opens X) ↔ ∀ i, s ⊆ U i := by
  rw [coe_iInf, Set.subset_iInter_iff]

/-- A set has closure inside an open exactly when that open can be
completed to a cover by a second open disjoint from the set. -/
theorem closure_subset_iff_exists_disjoint {X : Type*} [TopologicalSpace X]
    {s : Set X} (V : Opens X) :
    closure s ⊆ V ↔ ∃ U : Opens X, U ⊔ V = ⊤ ∧ Disjoint (U : Set X) s := by
  constructor
  · intro h
    refine ⟨⟨_, isClosed_closure.isOpen_compl⟩, ?_, disjoint_compl_left.mono_right subset_closure⟩
    exact top_unique fun _ _ ↦ or_iff_not_imp_left.mpr fun hx ↦ h (not_not.mp hx)
  · rintro ⟨U, hUV, hd⟩
    have h : closure s ⊆ (U : Set X)ᶜ := closure_minimal
      (fun _ hx ↦ Set.disjoint_left.mp hd.symm hx) U.isOpen.isClosed_compl
    intro x hx
    have hu : x ∈ U ⊔ V := hUV.symm ▸ (show x ∈ (⊤ : Opens X) from trivial)
    exact Or.resolve_left hu (h hx)

end TopologicalSpace.Opens

open TopologicalSpace

/-- On a compact space a condition on neighborhoods that holds around
every point holds on the members of a finite open cover. -/
theorem CompactSpace.exists_finset_opens_cover {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {P : Opens X → Prop}
    (h : ∀ s : X, ∃ U : Opens X, s ∈ U ∧ P U) :
    ∃ 𝒰 : Finset (Opens X), (∀ s : X, ∃ U ∈ 𝒰, s ∈ U) ∧ ∀ U ∈ 𝒰, P U := by
  classical
  obtain ⟨t, ht, hfin, hcover⟩ := isCompact_univ.elim_finite_subcover_image
    (b := {U : Opens X | P U}) (c := fun U ↦ U.carrier) (fun U _ ↦ U.isOpen)
    (fun s _ ↦ Set.mem_iUnion₂.mpr (by
      obtain ⟨U, hs, hU⟩ := h s
      exact ⟨U, hU, hs⟩))
  refine ⟨hfin.toFinset, fun s ↦ ?_, fun _ hU ↦ ht (hfin.mem_toFinset.mp hU)⟩
  obtain ⟨U, hU, hs⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ s))
  exact ⟨U, hfin.mem_toFinset.mpr hU, hs⟩
