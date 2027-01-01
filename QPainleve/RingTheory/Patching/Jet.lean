/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Patching.TorsionQuotient
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.RingTheory.Henselization.Neighbourhood
import QPainleve.LinearAlgebra.Span.Image
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.LinearAlgebra.Quotient.Basic

/-! # Finite jets under extension of scalars along a formal patch -/

public noncomputable section

open Submodule
open scoped Pointwise

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {z : R} {w : S}

variable (hf : IsBaseChange S f)
    (hspan : span S (Set.range f) = ⊤)
    (hw : algebraMap R S z = w)

local notation "g" => LinearMap.toSemilinearMapOfCompHom (σ := algebraMap R S) f
  (fun a x ↦ Eq.symm (IsScalarTower.algebraMap_smul S a x))

local notation "V(" n ")" => ((z ^ n) • (⊤ : Submodule R M))
local notation "W(" n ")" => ((w ^ n) • (⊤ : Submodule S N))

namespace LinearMap

variable (f)

include hspan hw in
/-- Surjectivity modulo the parameter yields representatives at every order. -/
theorem exists_sub_mem_pow_smul_top (hs : Function.Surjective (Ideal.quotientMap
    ((Ideal.span {z}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (n : ℕ) (y : N) : ∃ x, f x - y ∈ W(n) := by
  have he := (g).span_image_smul_top (by simpa using hspan) (z ^ n)
  rw [LinearMap.coe_toSemilinearMapOfCompHom, map_pow, hw] at he
  rw [← he]
  apply f.exists_sub_mem_span_image hspan hs
  exact eq_top_iff'.mpr fun m ↦ (Ideal.mem_primaryComponent_span_singleton_iff z).mpr
    ⟨n, by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.smul_mem_pointwise_smul x _ ⊤ mem_top)⟩

end LinearMap

namespace IsBaseChange

variable {n : ℕ} (hq : Function.Bijective (Ideal.quotientMap
    ((Ideal.span {z ^ n}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))

/-- The order-`n` scalar comparison alone identifies the two modules of jets. -/
def jetEquiv : (M ⧸ V(n)) ≃ₗ[R] (N ⧸ W(n)) :=
  hf.quotientEquivOfIsTorsionBySet (by
    simpa only [map_pow, hw, LinearMap.coe_toSemilinearMapOfCompHom] using
      (g).span_image_smul_top (by simpa using hf.span_range_eq_top) (z ^ n)) hq
    ((Module.isTorsionBySet_span_singleton_iff _).mpr
      (Module.isTorsionBy_quotient_element_smul M _))

@[simp] theorem jetEquiv_mk (x : M) :
    hf.jetEquiv hw hq (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  hf.quotientEquivOfIsTorsionBySet_mk _ hq _ x

include hf hw hq in
/-- Vanishing to a given order is detected after extension. -/
theorem comap_pow_smul_top :
    (W(n).restrictScalars R).comap f = V(n) :=
  let e := (hf.jetEquiv hw hq).trans (Submodule.Quotient.restrictScalarsEquiv R W(n)).symm
  (Submodule.eq_comap_of_mkQ_apply_eq_of_injective (f := f) (c := e.toLinearMap)
    (fun x ↦ by simp [e, Submodule.Quotient.restrictScalarsEquiv_symm_mk]) e.injective).symm

/-- Comparison commutes with truncating jets. -/
theorem jetEquiv_factor {m : ℕ} (h : m ≤ n) (x : M ⧸ V(n)) :
    hf.jetEquiv hw (by
      rw [← TauCeti.Henselization.reducedMap_eq_quotientMap]
      exact TauCeti.Henselization.reducedMap_bijective_of_le _
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow z h)) S
        (by rwa [TauCeti.Henselization.reducedMap_eq_quotientMap]))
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
