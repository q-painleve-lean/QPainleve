/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Patching.TorsionQuotient
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import QPainleve.RingTheory.Ideal.Quotient.Operations
import QPainleve.LinearAlgebra.Span.Image

/-! # Finite jets under extension of scalars along a formal patch -/

public noncomputable section

open Submodule
open scoped Pointwise

/-- The order-`n` vanishing submodule extends to the order-`n` one. -/
theorem LinearMap.span_image_pow_smul_top {R S M N : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) {z : R} {w : S}
    (hspan : span S (Set.range f) = ⊤) (hw : algebraMap R S z = w) (n : ℕ) :
    span S (f '' (z ^ n • ⊤ : Submodule R M)) = w ^ n • (⊤ : Submodule S N) := by
  rw [f.span_image_smul_top hspan, map_pow, hw]

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {z : R} {w : S}

variable (hf : IsBaseChange S f)
    (hspan : span S (Set.range f) = ⊤)
    (hw : algebraMap R S z = w)

local notation "V(" n ")" => ((z ^ n) • (⊤ : Submodule R M))
local notation "W(" n ")" => ((w ^ n) • (⊤ : Submodule S N))

namespace LinearMap

variable (f)

include hspan hw in
/-- Surjectivity modulo the parameter yields representatives at every order. -/
theorem exists_sub_mem_pow_smul_top (hs : Function.Surjective (Ideal.quotientMap
    ((Ideal.span {z}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (n : ℕ) (y : N) : ∃ x, f x - y ∈ W(n) := by
  rw [← f.span_image_pow_smul_top hspan hw n]
  apply f.exists_sub_mem_span_image hspan hs
  exact (isTorsion'_quotient_iff _ _).mpr fun x ↦
    ⟨z ^ n, ⟨n, rfl⟩, Submodule.smul_mem_pointwise_smul x _ ⊤ mem_top⟩

end LinearMap

namespace IsBaseChange

variable {n : ℕ} (hq : Function.Bijective (Ideal.quotientMap
    ((Ideal.span {z ^ n}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))

include hf hw hq in
/-- Vanishing to a given order is detected after extension. -/
theorem comap_pow_smul_top :
    (W(n).restrictScalars R).comap f = V(n) := by
  rw [← f.span_image_pow_smul_top hf.span_range_eq_top hw n]
  exact hf.comap_span_image_eq_of_isTorsionBySet hq
    ((Module.isTorsionBySet_span_singleton_iff _).mpr
      (Module.isTorsionBy_quotient_element_smul M _))

/-- The order-`n` scalar comparison alone identifies the two modules of jets. -/
def jetEquiv : (M ⧸ V(n)) ≃ₗ[R] (N ⧸ W(n)) :=
  hf.quotientEquivOfIsTorsionBySet (f.span_image_pow_smul_top hf.span_range_eq_top hw n) hq
    ((Module.isTorsionBySet_span_singleton_iff _).mpr
      (Module.isTorsionBy_quotient_element_smul M _))

@[simp] theorem jetEquiv_mk (x : M) :
    hf.jetEquiv hw hq (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  hf.quotientEquivOfIsTorsionBySet_mk _ hq _ x

@[simp] theorem jetEquiv_symm_mk (x : M) :
    (hf.jetEquiv hw hq).symm (Submodule.Quotient.mk (f x)) = Submodule.Quotient.mk x :=
  hf.quotientEquivOfIsTorsionBySet_symm_mk _ hq _ x

/-- Comparison commutes with truncating jets. -/
theorem jetEquiv_factor {m : ℕ} (h : m ≤ n) (x : M ⧸ V(n)) :
    hf.jetEquiv hw (Ideal.quotientMap_bijective_of_le
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow z h)) hq)
        (factor (smul_top_le_smul_top_of_dvd (pow_dvd_pow z h)) x) =
      factor (smul_top_le_smul_top_of_dvd (pow_dvd_pow w h)) (hf.jetEquiv hw hq x) := by
  exact hf.quotientEquivOfIsTorsionBySet_factor _ hq _ _ _ _ _ _ x

/-- Original and extended conditions cut out the very same submodule
of jets. No bound on `P` is necessary, since taking jets adds the
order-`n` vanishing condition to the kernel. -/
theorem map_jetEquiv_map_mkQ (P : Submodule R M) :
    (P.map V(n).mkQ).map (hf.jetEquiv hw hq).toLinearMap =
      ((span S (f '' P)).map W(n).mkQ).restrictScalars R := by
  exact hf.map_quotientEquivOfIsTorsionBySet_map_mkQ _ hq _ P

end IsBaseChange
