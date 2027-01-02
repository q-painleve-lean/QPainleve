/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Span
import TauCeti.LinearAlgebra.Quotient.Basic

/-! # Quotient comparison for a submodule and its extended span -/

public noncomputable section

open Submodule TensorProduct

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N}
    {P : Submodule R M} {Q : Submodule S N}
    (hf : IsBaseChange S f)
    (he : span S (f '' P) = Q)

private def mapQSpan : (M ⧸ P) →ₗ[R] (N ⧸ Q) :=
  P.mapQ (Q.restrictScalars R) f fun _ hx ↦ by
    change f _ ∈ Q
    rw [← he]
    exact subset_span ⟨_, hx, rfl⟩

include hf in
private theorem isBaseChange_mapQSpan : IsBaseChange S (mapQSpan he) :=
  (hf.quotient_iff_span_image_eq (g := mapQSpan he) (fun x ↦ Submodule.mapQ_apply _ _ _ x)).mpr he

include hf in
/-- Injectivity on quotient classes suffices to recover the original submodule. -/
theorem comap_span_image_eq_of_injective
    (hi : Function.Injective (TensorProduct.mk R S (M ⧸ P) 1)) :
    ((span S (f '' P)).restrictScalars R).comap f = P := by
  have hle : P ≤ ((span S (f '' P)).restrictScalars R).comap f :=
    fun _ hx ↦ subset_span ⟨_, hx, rfl⟩
  have hq := hf.isBaseChange_mapQSpan (P := P) (Q := span S (f '' P)) rfl
  exact le_antisymm
    ((Submodule.mapQ_injective_iff P _ f hle).mp
      ((LinearMap.injective_iff_tensorProduct_mk_injective hq.liftBaseChange_injective).mpr hi)) hle

variable (hb : Function.Bijective (TensorProduct.mk R S (M ⧸ P) 1))

/-- If every tensor class has a unique representative over the original ring,
extension induces an equivalence of the two quotients over that ring. -/
def quotientEquivOfBijective : (M ⧸ P) ≃ₗ[R] (N ⧸ Q) :=
  (LinearEquiv.ofBijective _ hb).trans ((hf.isBaseChange_mapQSpan he).equiv.restrictScalars R)

@[simp] theorem quotientEquivOfBijective_mk (x : M) :
    hf.quotientEquivOfBijective he hb (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) := by
  change (hf.isBaseChange_mapQSpan he).equiv (1 ⊗ₜ[R] Submodule.Quotient.mk x) = _
  rw [IsBaseChange.equiv_tmul, one_smul]
  exact Submodule.mapQ_apply _ _ _ x

@[simp] theorem quotientEquivOfBijective_symm_mk (x : M) :
    (hf.quotientEquivOfBijective he hb).symm (Submodule.Quotient.mk (f x)) =
      Submodule.Quotient.mk x :=
  (hf.quotientEquivOfBijective he hb).symm_apply_eq.mpr
    (hf.quotientEquivOfBijective_mk he hb x).symm

/-- The comparison commutes with the quotient maps for nested submodules. -/
theorem quotientEquivOfBijective_factor {P' : Submodule R M} {Q' : Submodule S N}
    (he' : span S (f '' P') = Q')
    (hb' : Function.Bijective (TensorProduct.mk R S (M ⧸ P') 1))
    (h : P ≤ P') (k : Q ≤ Q') (x : M ⧸ P) :
    hf.quotientEquivOfBijective he' hb' (factor h x) =
      factor k (hf.quotientEquivOfBijective he hb x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
  rw [quotientEquivOfBijective_mk]
  exact hf.quotientEquivOfBijective_mk he' hb' x

end IsBaseChange

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N]

/-- Surjectivity on quotient classes gives representatives in the original module
modulo any extended span, whenever the image spans the target. -/
theorem exists_sub_mem_of_surjective (f : M →ₗ[R] N) {P : Submodule R M} {Q : Submodule S N}
    (hspan : span S (Set.range f) = ⊤) (he : span S (f '' P) = Q)
    (hs : Function.Surjective (TensorProduct.mk R S (M ⧸ P) 1)) (y : N) :
    ∃ x : M, f x - y ∈ Q := by
  have surj : Function.Surjective (f.liftBaseChange S) := by
    rwa [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range]
  obtain ⟨v, rfl⟩ := surj y
  have hq := (TensorProduct.isBaseChange R M S).isBaseChange_mapQSpan (P := P)
    (Q := span S (TensorProduct.mk R S M 1 '' (P : Set M))) rfl
  obtain ⟨a, ha⟩ := hq.equiv.surjective.comp hs (Submodule.Quotient.mk v)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P a
  have hx : TensorProduct.mk R S M 1 x - v ∈
      span S (TensorProduct.mk R S M 1 '' (P : Set M)) := by
    refine (Submodule.Quotient.eq _).mp ?_
    change hq.equiv (1 ⊗ₜ[R] Submodule.Quotient.mk x) = _ at ha
    rwa [IsBaseChange.equiv_tmul, one_smul] at ha
  refine ⟨x, ?_⟩
  have hm := Submodule.mem_map_of_mem (f := f.liftBaseChange S) hx
  rw [← he]
  simpa [Submodule.map_span, Set.image_image, Function.comp_def] using hm

end LinearMap
