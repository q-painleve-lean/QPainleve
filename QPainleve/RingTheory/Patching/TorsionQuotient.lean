/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.FormalGlueing.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange

/-!
# Transport of submodules with power-torsion quotient

Suppose a ring map induces isomorphisms modulo every power of a parameter.
In any extension of scalars along this map, extension by span and contraction
are mutually inverse on submodules whose quotients are power torsion.
No uniform exponent on the quotient or flatness of the ring map is required.
-/

public noncomputable section

open Submodule TensorProduct
open scoped Pointwise

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {z : R}
    {P : Submodule R M} {Q : Submodule S N}
    (hf : IsBaseChange S f)
    (hq : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((Ideal.span {z ^ n}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hp : Module.IsTorsion' (M ⧸ P) (Submonoid.powers z))
    (he : span S (f '' P) = Q)

/-- Scalar extension leaves a power-torsion quotient unchanged, with the
target submodule specified by any presentation of the extended span. -/
def torsionQuotientEquiv : (M ⧸ P) ≃ₗ[R] (N ⧸ Q) :=
  (LinearEquiv.ofBijective (TensorProduct.mk R S (M ⧸ P) 1)
    (TauCeti.tensorProduct_mk_bijective_of_isTorsion' hq hp)).trans
    ((P.baseChangeQuotientEquiv hf.equiv (N' := Q) (by
      rw [restrictScalars_self, restrictScalars_self, ← hf.span_image_eq_map_baseChange,
        he])).restrictScalars R)

@[simp] theorem torsionQuotientEquiv_mk (x : M) :
    hf.torsionQuotientEquiv hq hp he (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  simp [torsionQuotientEquiv, -LinearMap.restrictScalars_self]

@[simp] theorem torsionQuotientEquiv_symm_mk (x : M) :
    (hf.torsionQuotientEquiv hq hp he).symm (Submodule.Quotient.mk (f x)) =
      Submodule.Quotient.mk x :=
  (hf.torsionQuotientEquiv hq hp he).symm_apply_eq.mpr (by simp)

include hf hq hp in
/-- Contraction recovers every submodule with power-torsion quotient. -/
theorem comap_span_image_eq_of_isTorsion' :
    ((span S (f '' P)).restrictScalars R).comap f = P := by
  ext x
  change f x ∈ span S (f '' P) ↔ x ∈ P
  rw [← Submodule.Quotient.mk_eq_zero, ← hf.torsionQuotientEquiv_mk hq hp rfl,
    map_eq_zero_iff _ (hf.torsionQuotientEquiv hq hp rfl).injective, Submodule.Quotient.mk_eq_zero]

/-- Naturality for nested conditions, in particular the truncation maps
between different orders of jets. -/
theorem torsionQuotientEquiv_factor {P' : Submodule R M} {Q' : Submodule S N}
    (hp' : Module.IsTorsion' (M ⧸ P') (Submonoid.powers z))
    (he' : span S (f '' P') = Q') (h : P ≤ P') (k : Q ≤ Q') (x : M ⧸ P) :
    hf.torsionQuotientEquiv hq hp' he' (factor h x) =
      factor k (hf.torsionQuotientEquiv hq hp he x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
  rw [torsionQuotientEquiv_mk]
  exact hf.torsionQuotientEquiv_mk hq hp' he' x

include hf hq hp in
/-- Representatives in the original module suffice modulo the extended submodule. -/
theorem exists_sub_mem_span_image (y : N) : ∃ x, f x - y ∈ span S (f '' P) := by
  obtain ⟨a, ha⟩ := (hf.torsionQuotientEquiv hq hp rfl).surjective (Submodule.Quotient.mk y)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P a
  exact ⟨x, (Submodule.Quotient.eq _).mp ((hf.torsionQuotientEquiv_mk hq hp rfl x).symm.trans ha)⟩

include hf hq hp in
/-- Extension preserves power torsion of the quotient. -/
theorem isTorsion'_quotient_span_image :
    Module.IsTorsion' (N ⧸ span S (f '' P)) (Submonoid.powers (algebraMap R S z)) := by
  refine (isTorsion'_quotient_iff _ _).mpr fun y ↦ ?_
  obtain ⟨x, hx⟩ := hf.exists_sub_mem_span_image hq hp y
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isTorsion'_quotient_iff _ _).mp hp x
  refine ⟨algebraMap R S z ^ n, ⟨n, rfl⟩, ?_⟩
  have ha := (span S (f '' P)).smul_mem (algebraMap R S z ^ n) hx
  rw [smul_sub, ← map_pow, IsScalarTower.algebraMap_smul, ← map_smul,
    IsScalarTower.algebraMap_smul] at ha
  rw [← map_pow, IsScalarTower.algebraMap_smul]
  exact ((span S (f '' P)).sub_mem_iff_right (subset_span ⟨_, hn, rfl⟩)).mp ha

/-- Contracting a submodule with power-torsion quotient along any linear
map gives a submodule with power-torsion quotient. -/
theorem _root_.Submodule.isTorsion'_quotient_comap (f : M →ₗ[R] N)
    (ht : Module.IsTorsion' (N ⧸ Q) (Submonoid.powers (algebraMap R S z))) :
    Module.IsTorsion' (M ⧸ (Q.restrictScalars R).comap f) (Submonoid.powers z) := by
  refine (isTorsion'_quotient_iff _ _).mpr fun x ↦ ?_
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isTorsion'_quotient_iff _ _).mp ht (f x)
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  change f (z ^ n • x) ∈ Q
  rwa [map_smul, ← IsScalarTower.algebraMap_smul S, map_pow]


include hf hq in
/-- Submodules with power-torsion quotient are generated by the image
of their contraction. -/
theorem span_image_comap_eq_of_isTorsion'
    (ht : Module.IsTorsion' (N ⧸ Q) (Submonoid.powers (algebraMap R S z))) :
    span S (f '' ((Q.restrictScalars R).comap f)) = Q := by
  let A := (Q.restrictScalars R).comap f
  have h : span S (f '' A) ≤ Q := span_le.mpr (Set.image_preimage_subset _ _)
  refine le_antisymm h fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := hf.exists_sub_mem_span_image hq (isTorsion'_quotient_comap f ht) y
  have hm : x ∈ A := (Q.sub_mem_iff_left hy).mp (h hx)
  exact ((span S (f '' A)).sub_mem_iff_right (subset_span ⟨x, hm, rfl⟩)).mp hx

/-- Extension and contraction identify the two ordered sets of
submodules with power-torsion quotient. In particular this transports
all nested flags at once. -/
def torsionSubmoduleOrderIso :
    {A : Submodule R M // Module.IsTorsion' (M ⧸ A) (Submonoid.powers z)} ≃o
    {B : Submodule S N // Module.IsTorsion' (N ⧸ B) (Submonoid.powers (algebraMap R S z))} where
  toFun A := ⟨span S (f '' A.val), hf.isTorsion'_quotient_span_image hq A.property⟩
  invFun B := ⟨(B.val.restrictScalars R).comap f, isTorsion'_quotient_comap f B.property⟩
  left_inv A := Subtype.ext (hf.comap_span_image_eq_of_isTorsion' hq A.property)
  right_inv B := Subtype.ext (hf.span_image_comap_eq_of_isTorsion' hq B.property)
  map_rel_iff' {A B} := by
    change span S (f '' A.val) ≤ span S (f '' B.val) ↔ A.val ≤ B.val
    refine ⟨fun h x hx ↦ ?_, fun h ↦ span_mono (Set.image_mono h)⟩
    rw [← hf.comap_span_image_eq_of_isTorsion' hq B.property]
    exact h (subset_span ⟨_, hx, rfl⟩)

@[simp] theorem torsionSubmoduleOrderIso_apply (A) :
    (hf.torsionSubmoduleOrderIso hq A).val = span S (f '' A.val) := by rfl

@[simp] theorem torsionSubmoduleOrderIso_symm_apply (B) :
    ((hf.torsionSubmoduleOrderIso hq).symm B).val = (B.val.restrictScalars R).comap f := by rfl

end IsBaseChange
