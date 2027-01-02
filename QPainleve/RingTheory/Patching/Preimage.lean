/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Patching.ExactSquare
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Testing membership after scalar extension in an exact square -/

public section

open LinearMap TensorProduct

namespace TauCeti.ExactSquare

variable {A B C D M N P : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] [AddCommGroup P] [Module B P] [Module D P] [Module C P]
    [IsScalarTower B D P] [IsScalarTower C D P]

/-- An element after extension to `B` comes from the original module
exactly when its image on the overlap comes from the `C` side. Exactness
at the middle term suffices even when the diagonal has a kernel. -/
theorem mem_range_iff_mem_span (h : ExactSquare A B C D)
    {i : M →ₗ[A] N} {f : N →ₗ[B] P} (hi : IsBaseChange B i) (hf : IsBaseChange D f) (x : N) :
    x ∈ range i ↔ f x ∈ Submodule.span C (Set.range (f ∘ i)) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact Submodule.subset_span ⟨m, rfl⟩
  let := Module.compHom P (algebraMap A B)
  have := IsScalarTower.of_compHom A B P
  have := IsScalarTower.to₁₃₄ A B D P
  have := IsScalarTower.to₁₂₄ A C D P
  let g := f.restrictScalars A ∘ₗ i
  let e := (hi.comp hf).equiv
  intro hx
  change f x ∈ Submodule.span C (range g : Set P) at hx
  rw [← range_liftBaseChange] at hx
  obtain ⟨v, hv⟩ := hx
  have hu : g.liftBaseChange B (hi.equiv.symm x) = f x := by
    unfold g
    rw [← comp_liftBaseChange, ← hi.equiv_toLinearMap, comp_apply,
      LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  obtain ⟨m, hm⟩ := (h.exact_patchingDiagonal_patchingDifference M (hi.equiv.symm x, v)).mp
    (e.injective (by
      rw [patchingDifference_apply, map_sub, map_zero, sub_eq_zero, ← e.coe_toLinearMap]
      unfold e
      rw [IsBaseChange.equiv_toLinearMap]
      exact (liftBaseChange_rTensor_algebraLinearMap D g (hi.equiv.symm x)).trans
        (hu.trans (hv.symm.trans (liftBaseChange_rTensor_algebraLinearMap D g v).symm))))
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hm
  exact ⟨m, hi.equiv.symm.injective ((hi.equiv_symm_apply m).trans hm.1)⟩

/-- In a patching square, extension of a spanning submodule reflects
membership. Neither the submodule nor the ambient module needs to be finite projective. -/
theorem mem_span_image_iff [Module C M] [IsScalarTower A C M] (h : ExactSquare A B C D)
    (S : Submonoid A) [IsLocalization S C] {f : M →ₗ[C] P} (hf : IsBaseChange D f)
    (L : Submodule A M) (hL : Submodule.span C (L : Set M) = ⊤) (x : M) :
    f x ∈ Submodule.span B (f '' L) ↔ x ∈ L := by
  have hp := L.isBaseChange_subtype_of_span_eq_top S hL
  simpa only [Set.range_comp, Submodule.range_subtype, ← LinearMap.coe_range] using
    (h.symm.mem_range_iff_mem_span hp hf x).symm

end TauCeti.ExactSquare
