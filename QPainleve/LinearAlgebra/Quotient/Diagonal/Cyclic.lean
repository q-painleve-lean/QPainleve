/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Intersection
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Independent
import TauCeti.LinearAlgebra.Span.Basic

/-! # Cyclic vectors forced by index stability -/

public section

open LinearMap

namespace Submodule.IsIndexStable

variable {ι β K B M : Type*} [Field K] [Semiring B] [Algebra K B]
    [AddCommGroup M] [Module K M] {A : B →ₐ[K] Module.End K M}
    {P : ι → Submodule K M} [Finite ι]

/-- A nonzero vector common to all steps is cyclic if every translate
by a member of a spanning family lies in all but at most one step. -/
theorem surjective_of_span_eq_top_of_forall_mem
    (hp : IsIndexStable (fun a ↦ A a) P)
    {b : β → B} (hb : span K (Set.range b) = ⊤) {x : M}
    (hx : x ∈ ⨅ i, P i) (hn : x ≠ 0)
    (h : ∀ k i, A (b k) x ∈ P i ∨ ∀ j, j ≠ i → A (b k) x ∈ P j) :
    Function.Surjective fun a ↦ A a x := by
  let L : B →ₗ[K] M := A.toLinearMap.flip x
  have hs : ∀ a, range L ∈ (A a).invtSubmodule := by
    intro a
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    rintro _ ⟨c, rfl⟩
    refine ⟨a * c, ?_⟩
    change A (a * c) x = A a (A c x)
    rw [map_mul, mul_apply_eq_comp]
  have he : x ∈ range L := ⟨1, by simp [L]⟩
  refine range_eq_top.mp (hp.eq_top_of_surjective_pi_mkQ hs
    ((Submodule.ne_bot_iff _).mpr ⟨x, ⟨he, hx⟩, hn⟩) ?_)
  refine surjective_pi_mkQ_of_span_eq_top _ (x := L.rangeRestrict ∘ b) ?_ h
  rw [Set.range_comp]
  exact span_image_eq_top_of_surjective hb L.surjective_rangeRestrict

end Submodule.IsIndexStable
