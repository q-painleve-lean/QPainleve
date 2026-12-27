/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Extending a family independent in the closed fiber
-/

public section

open Module TensorProduct IsLocalRing

namespace Module.Basis

variable {R M ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Flat R M]

/-- Complete prescribed lifts of an independent family in the closed fiber
by choosing a subfamily of any given generating family. -/
theorem exists_extension_of_linearIndependent_residue {κ : Type*} (v : ι → M)
    (h : LinearIndependent (ResidueField R) (TensorProduct.mk R (ResidueField R) M 1 ∘ v))
    (e : κ → M) (he : Submodule.span R (Set.range e) = ⊤) :
    ∃ (s : Set κ) (b : Basis (ι ⊕ s) R M), (∀ i, b (.inl i) = v i) ∧
      ∀ j : s, b (.inr j) = e j := by
  let k := ResidueField R
  let π := TensorProduct.mk R k M 1
  have hs : Submodule.span k (Set.range (π ∘ e)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.baseChange_span, he, Submodule.baseChange_top]
  obtain ⟨s, hi, ht⟩ := h.exists_linearIndependent_sumElim hs
  let w := Sum.elim v (fun j : s ↦ e j)
  have hw : π ∘ w = Sum.elim (π ∘ v) (fun j : s ↦ π (e j)) := by
    exact Sum.comp_elim ..
  have : Module.Free R M := Module.free_of_flat_of_isLocalRing
  have := Module.finitePresentation_of_projective R M
  obtain ⟨b, hb⟩ := Module.exists_basis_of_basis_baseChange (R := R) w
    (hw.symm ▸ hi) (hw.symm ▸ ht)
    (Module.Flat.rTensor_preserves_injective_linearMap (maximalIdeal R).subtype
      Subtype.val_injective)
  exact ⟨s, b, fun i ↦ hb (.inl i), fun j ↦ hb (.inr j)⟩

end Module.Basis
