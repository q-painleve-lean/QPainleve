/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Bounded quotients and intermediate submodules under completion

If the cokernel is killed by a power of the ideal, completion does not
change it. All intermediate steps can be recovered by inverse image, even
when the original module is not separated.
-/

public noncomputable section

open Submodule LinearMap

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {k : ℕ} {f : M →ₗ[R] N}
    (hk : I ^ k • (⊤ : Submodule R N) ≤ LinearMap.range f)

include hk in
/-- Completion preserves an injection with bounded cokernel. -/
theorem map_injective_of_pow_smul_top_le_range (hf : Function.Injective f) :
    Function.Injective (map I f) := by
  refine map_injective_of_comap_pow_smul_top_le (k := k) fun n ↦ ?_
  refine (comap_mono ((LinearMap.range f).pow_add_smul_top_le_pow_smul hk n)).trans ?_
  rw [comap_smul'' hf le_rfl]
  exact smul_mono_right _ le_top

include hk in
/-- The completed image contains every element with zero order-`k` residue. -/
theorem ker_eval_le_range_map :
    (eval I N k).ker ≤ (LinearMap.range (map I f)).restrictScalars R := by
  rw [← restrictScalars_range_ofPowSMul_eq_ker_eval, range_map_eq_range_map_subtype I f]
  rintro _ ⟨y, rfl⟩
  exact ⟨map I (Submodule.inclusion hk) y, by rw [map_comp_apply]; rfl⟩

include hk in
/-- A representative of the order-`k` residue decides membership in the
completed image. -/
theorem mem_range_map_iff_of_eval_eq {x : AdicCompletion I N} {y : N}
    (hy : eval I N k x = Submodule.Quotient.mk y) :
    x ∈ LinearMap.range (map I f) ↔ y ∈ LinearMap.range f := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (eval I M k u)
    rw [eval_map_of_eval_eq_mk f hm.symm, Submodule.Quotient.eq] at hy
    exact (LinearMap.range f).sub_mem_iff_right (LinearMap.mem_range_self f m) |>.mp (hk hy)
  · rintro ⟨m, rfl⟩
    have h : x - map I f (of I _ m) ∈ (eval I N k).ker := by
      rw [mem_ker, map_sub, map_of, eval_of, hy, mkQ_apply, sub_self]
    exact ((LinearMap.range (map I f)).sub_mem_iff_left (LinearMap.mem_range_self _ _)).mp
      (ker_eval_le_range_map hk h)

include hk in
/-- The completed image pulls back to the original image. -/
theorem comap_of_range_map :
    ((LinearMap.range (map I f)).restrictScalars R).comap (of I N) = LinearMap.range f := by
  ext x
  exact mem_range_map_iff_of_eval_eq hk (eval_of I N k x)

include hk in
/-- Completion preserves and reflects containment in the image of a map
with bounded cokernel. Only the map defining the upper bound needs this hypothesis. -/
theorem range_map_le_iff_of_pow_smul_top_le_range {P : Type*} [AddCommGroup P] [Module R P]
    (g : P →ₗ[R] N) :
    LinearMap.range (map I g) ≤ LinearMap.range (map I f) ↔
      LinearMap.range g ≤ LinearMap.range f := by
  constructor
  · intro h
    rw [← comap_of_range_map hk]
    rintro _ ⟨x, rfl⟩
    exact h ⟨of I _ x, map_of I g x⟩
  · intro h
    rw [range_map_eq_range_map_subtype I g, range_map_eq_range_map_subtype I f]
    rintro _ ⟨x, rfl⟩
    exact ⟨map I (Submodule.inclusion h) x, by rw [map_comp_apply]; rfl⟩

include hk in
theorem range_of_sup_range_map :
    LinearMap.range (of I N) ⊔ (LinearMap.range (map I f)).restrictScalars R = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, hy⟩ := (I ^ k • ⊤ : Submodule R N).mkQ_surjective (eval I N k x)
  exact mem_sup.mpr ⟨_, ⟨y, rfl⟩, x - of I N y, ker_eval_le_range_map hk
    (by rw [mem_ker, map_sub, eval_of, hy, sub_self]), add_sub_cancel ..⟩

/-- The canonical comparison on quotients is an isomorphism for bounded
cokernel, with no finiteness hypothesis on the ideal. -/
def quotientRangeMapEquiv (hk : I ^ k • (⊤ : Submodule R N) ≤ LinearMap.range f) :
    (N ⧸ LinearMap.range f) ≃ₗ[R]
      AdicCompletion I N ⧸ (LinearMap.range (map I f)).restrictScalars R :=
  (quotEquivOfEq _ _ (comap_of_range_map hk).symm).trans
    ((of I N).quotientComapEquivOfSupEqTop _ (range_of_sup_range_map hk))

@[simp] theorem quotientRangeMapEquiv_mk (x : N) :
    quotientRangeMapEquiv hk (Submodule.Quotient.mk x) = Submodule.Quotient.mk (of I N x) := by
  rw [quotientRangeMapEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    quotientComapEquivOfSupEqTop_mk]

@[simp] theorem quotientRangeMapEquiv_symm_mk_of (x : N) :
    (quotientRangeMapEquiv hk).symm (Submodule.Quotient.mk (of I N x)) =
      Submodule.Quotient.mk x :=
  (quotientRangeMapEquiv hk).symm_apply_eq.mpr (quotientRangeMapEquiv_mk hk x).symm

variable (I N k)

/-- All submodules containing the order-`k` bound correspond to submodules
of the completion containing the kernel of reduction at that order. This
transports whole flags without assuming any splitting of their grades. -/
def boundedSubmoduleOrderIso :
    Set.Ici (I ^ k • (⊤ : Submodule R N)) ≃o
      Set.Ici (LinearMap.range (ofPowSMul I N k)) where
  toFun P := ⟨LinearMap.range (map I P.val.subtype), by
    have h : I ^ k • (⊤ : Submodule R N) ≤ LinearMap.range P.val.subtype :=
      le_trans P.property P.val.range_subtype.ge
    have e := ker_eval_le_range_map h
    rw [← restrictScalars_range_ofPowSMul_eq_ker_eval] at e
    exact e⟩
  invFun Q := ⟨(Q.val.restrictScalars R).comap (of I N), by
    intro x hx
    apply Q.property
    have h : of I N x ∈ (eval I N k).ker := by
      rw [mem_ker, eval_of, mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [← restrictScalars_range_ofPowSMul_eq_ker_eval] at h
    exact h⟩
  left_inv P := by
    have h : I ^ k • (⊤ : Submodule R N) ≤ LinearMap.range P.val.subtype :=
      le_trans P.property P.val.range_subtype.ge
    exact Subtype.ext ((comap_of_range_map h).trans P.val.range_subtype)
  right_inv Q := by
    let P := (Q.val.restrictScalars R).comap (of I N)
    have hQ : (eval I N k).ker ≤ Q.val.restrictScalars R := by
      rw [← restrictScalars_range_ofPowSMul_eq_ker_eval]
      exact Q.property
    have h : I ^ k • (⊤ : Submodule R N) ≤ LinearMap.range P.subtype := by
      rw [range_subtype]
      intro x hx
      exact hQ (by rw [mem_ker, eval_of, mkQ_apply]; exact (Submodule.Quotient.mk_eq_zero _).mpr hx)
    apply Subtype.ext
    ext x
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (eval I N k x)
    change x ∈ LinearMap.range (map I P.subtype) ↔ x ∈ Q.val
    rw [mem_range_map_iff_of_eval_eq h hy.symm, range_subtype]
    have hd : x - of I N y ∈ Q.val :=
      hQ (by rw [mem_ker, map_sub, eval_of, mkQ_apply, hy, sub_self])
    change of I N y ∈ Q.val ↔ x ∈ Q.val
    rw [← Q.val.add_mem_iff_right hd, sub_add_cancel]
  map_rel_iff' {P Q} := by
    have hQ : I ^ k • (⊤ : Submodule R N) ≤ LinearMap.range Q.val.subtype :=
      le_trans Q.property Q.val.range_subtype.ge
    change LinearMap.range (map I P.val.subtype) ≤ LinearMap.range (map I Q.val.subtype) ↔
      P.val ≤ Q.val
    rw [range_map_le_iff_of_pow_smul_top_le_range hQ, range_subtype, range_subtype]

@[simp] theorem boundedSubmoduleOrderIso_apply (P) :
    (boundedSubmoduleOrderIso I N k P).val = LinearMap.range (map I P.val.subtype) := by
  rfl

@[simp] theorem boundedSubmoduleOrderIso_symm_apply (Q) :
    ((boundedSubmoduleOrderIso I N k).symm Q).val =
      (Q.val.restrictScalars R).comap (of I N) := by rfl

end AdicCompletion
