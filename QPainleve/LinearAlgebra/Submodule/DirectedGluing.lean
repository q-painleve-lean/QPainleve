/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
import TauCeti.LinearAlgebra.Submodule.EqOn

/-! # Extending semilinear maps by a directed family of partial maps -/

public section

namespace Submodule

variable {R S M N ι : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S}

/-- A spanning family of semilinear maps extends uniquely to the ambient module
if every map is contained in some member of a directed family of partial maps.
The directed family may use a different index type. -/
theorem existsUnique_extension_of_directed {κ : Type*}
    (A : ι → Submodule R M) (ht : ⨆ i, A i = ⊤) (f : ∀ i, A i →ₛₗ[σ] N)
    (u : κ → M →ₛₗ.[σ] N) (hu : Directed (· ≤ ·) u)
    (he : ∀ i, ∃ k, (⟨A i, f i⟩ : M →ₛₗ.[σ] N) ≤ u k) :
    ∃! g : M →ₛₗ[σ] N, ∀ i (x : A i), g x.val = f i x := by
  let p (i : ι) : M →ₛₗ.[σ] N := ⟨A i, f i⟩
  let g := LinearPMap.sSup (Set.range u) hu.directedOn_range
  have hg (i : ι) : p i ≤ g := by
    obtain ⟨k, hk⟩ := he i
    exact hk.trans (LinearPMap.le_sSup _ (Set.mem_range_self k))
  have htop : g.domain = ⊤ := top_unique (ht.ge.trans (iSup_le fun i ↦ (hg i).1))
  have h (i : ι) (x : A i) : g.toLinearMap htop x.val = f i x :=
    (LinearPMap.apply_comp_inclusion (hg i) x).symm
  exact ⟨_, h, fun g' hg' ↦ hom_ext_of_iSup_eq_top ht fun i x hx ↦
    (hg' i ⟨x, hx⟩).trans (h i ⟨x, hx⟩).symm⟩

end Submodule
