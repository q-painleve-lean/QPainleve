/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Intersection
import TauCeti.Algebra.Module.Submodule.GroupAction

/-! # Quotient test for an index-stable algebra action -/

public section

open LinearMap

namespace Submodule.IsIndexStable

variable {ι β K B M : Type*} [Field K] [Semiring B] [Algebra K B]
    [AddCommGroup M] [Module K M] {A : B →ₐ[K] Module.End K M}
    {P : ι → Submodule K M}

/-- Suppose each member of a spanning family of the algebra sends at least one step into
a fixed subspace. At positive index the subspace must be the whole space.
Different generators can use different steps. -/
theorem eq_top_of_span_eq_top_of_forall_map_le
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ mkQ (P i)))]
    (hp : IsIndexStable (fun a ↦ A a) P)
    (hi : 0 < (LinearMap.pi fun i ↦ mkQ (P i)).index)
    {b : β → B} (hb : span K (Set.range b) = ⊤)
    {V : Submodule K M} (h : ∀ j, ∃ i, (P i).map (A (b j)) ≤ V) : V = ⊤ := by
  let : Module B M := Module.compHom M A.toRingHom
  have : SMulCommClass B K M := ⟨fun a c x ↦ map_smul (A a) c x⟩
  let S := V.invariantCore B
  have hs : ∀ a, S ∈ (A a).invtSubmodule := fun a ↦
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr fun _ hx ↦
      smul_mem_invariantCore a hx
  by_contra hv
  have ht : S ≠ ⊤ := fun he ↦ hv (top_unique (he ▸ invariantCore_le B V))
  obtain ⟨v, hmem, hv⟩ := (Submodule.ne_bot_iff _).mp (hp.iInf_map_mkQ_ne_bot hs hi ht)
  obtain ⟨x, rfl⟩ := S.mkQ_surjective v
  apply hv
  rw [← mem_ker, ker_mkQ]
  rw [mem_invariantCore]
  let L : B →ₗ[K] M := A.toLinearMap.flip x
  suffices V.comap L = ⊤ from fun a ↦ show a ∈ V.comap L from this.symm ▸ mem_top
  rw [eq_top_iff, ← hb, span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := h j
  obtain ⟨y, hy, he⟩ := (mem_iInf _).mp hmem i
  have hxy : x - y ∈ S := by
    rw [← ker_mkQ S, mem_ker, map_sub, he, sub_self]
  have hx : A (b j) (x - y) ∈ V := (mem_invariantCore (Γ := B)).mp hxy (b j)
  rw [map_sub] at hx
  exact (sub_mem_iff_left V (hi (mem_map_of_mem hy))).mp hx

end Submodule.IsIndexStable
