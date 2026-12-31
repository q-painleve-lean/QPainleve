/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Testing images after adjoining a fixed submodule -/

public section

namespace Submodule

variable {R S : Type*} [Semiring R] [Ring S] {σ : R →+* S} [RingHomSurjective σ]
    {M N M' N' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']

/-- For a square commuting modulo `Q` on `C`, a map taking `P` into `Q`
respects the enlarged submodules exactly when the map on representatives
respects `C` and `C'`. Only the target needs to contain the full inverse
image of the lower bound. -/
theorem map_sup_map_le_iff {P : Submodule R N} {Q : Submodule S N'}
    {C : Submodule R M} {C' : Submodule S M'}
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N') (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N')
    (hg : P.map g ≤ Q) (hc : Q.comap i' ≤ C') (he : ∀ x ∈ C, g (i x) - i' (f x) ∈ Q) :
    (P ⊔ C.map i).map g ≤ Q ⊔ C'.map i' ↔ C.map f ≤ C' := by
  rw [map_sup, sup_le_iff, and_iff_right (hg.trans le_sup_left), ← map_comp,
    map_le_iff_le_comap, map_le_iff_le_comap]
  have hm : (Q ⊔ C'.map i').comap i' = C' := by
    rw [sup_comm, comap_map_sup_of_comap_le hc]
  have h (x) (hx : x ∈ C) : g (i x) ∈ Q ⊔ C'.map i' ↔ f x ∈ C' := by
    have hh : g (i x) - i' (f x) ∈ Q ⊔ C'.map i' := mem_sup_left (he x hx)
    rw [← sub_add_cancel (g (i x)) (i' (f x)), Submodule.add_mem_iff_right _ hh,
      ← mem_comap, hm]
  exact ⟨fun H x hx ↦ (h x hx).mp (H hx), fun H x hx ↦ (h x hx).mpr (H hx)⟩

end Submodule
