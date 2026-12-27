/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Lift

/-!
# Coordinates on a submodule quotient over a smaller ring

Interpolation is needed only for the selected coordinates. The coordinate
maps may be linear only after restriction of scalars.
-/

public noncomputable section

namespace Submodule

variable {R S M ι : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {c : ∀ i, M →ₗ[R] V i} (N : Submodule S M) {W : Set ι}

/-- A family of linear coefficients with common kernel `N` gives product coordinates
on the quotient when it can interpolate prescribed values on the chosen set. -/
def quotientEquivPi
    (hk : ∀ x, x ∈ N ↔ ∀ i ∈ W, c i x = 0)
    (hs : ∀ v : ∀ i, V i, ∃ x, ∀ i ∈ W, c i x = v i) :
    (M ⧸ N) ≃ₗ[R] ∀ i : W, V i.val := by
  let f := LinearMap.pi fun i : W ↦ c i.val
  have he : LinearMap.ker f = N.restrictScalars R := by
    ext x
    simp [f, funext_iff, Subtype.forall, hk]
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨w, rfl⟩ := Subtype.exists_pi_extension (p := (· ∈ W)) v
    obtain ⟨x, hx⟩ := hs w
    exact ⟨x, funext fun i ↦ hx i.val i.property⟩
  exact (Submodule.quotEquivOfEq _ _ he.symm).trans (f.quotKerEquivOfSurjective hf)

@[simp] theorem quotientEquivPi_mk
    (hk : ∀ x, x ∈ N ↔ ∀ i ∈ W, c i x = 0)
    (hs : ∀ v : ∀ i, V i, ∃ x, ∀ i ∈ W, c i x = v i) (x : M) (i : W) :
    quotientEquivPi N hk hs (Submodule.Quotient.mk x) i = c i.val x := by
  rfl

end Submodule
