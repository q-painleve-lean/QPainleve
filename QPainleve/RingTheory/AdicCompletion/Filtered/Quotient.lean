/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Filtered.Map
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Quotients by the image of a filtered map

If both images contain the respective layers at one finite precision,
completion preserves the quotient by the image. Only the target ideal
needs to be finitely generated.
-/

public noncomputable section

open AdicCompletion Submodule

namespace AdicCompletion

variable {R T N : Type*} [Semiring R] [CommRing T] [SMul R T]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    {J : Ideal T} {Q : Submodule R (AdicCompletion J N)} {n : ℕ} (hJ : J.FG)
    (hc : (J ^ n • ⊤ : Submodule T (AdicCompletion J N)).restrictScalars R ≤ Q)

include hJ hc in
/-- The order-`n` residue suffices to compute the quotient class. -/
theorem sub_of_mem_of_val_eq {x : AdicCompletion J N} {y : N}
    (hy : x.val n = Submodule.Quotient.mk y) :
    x - of J N y ∈ Q :=
  hc (SModEq.sub_mem.mp (hJ.smodEq_of_eval_eq N (n := n) (x := x) (m := y) hy))

include hJ hc in
theorem range_of_sup_eq_top_of_pow_smul_top_le :
    LinearMap.range ((of J N).restrictScalars R) ⊔ Q = ⊤ := by
  have hd := congrArg (Submodule.restrictScalars R)
    (sup_pow_smul_top_eq_top (AdicCompletion.range_of_sup_smul_top_eq_top hJ N) n)
  rw [restrictScalars_sup, restrictScalars_top, ← LinearMap.range_restrictScalars] at hd
  exact top_le_iff.mp (hd.ge.trans (sup_le_sup_left hc _))

end AdicCompletion

namespace LinearMap

section

variable {R S T M N : Type*} [Semiring R] [CommRing S] [CommRing T] [SMul R S] [SMul R T]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    {I : Ideal S} {J : Ideal T} (f : M →ₗ[R] N)
    (hf : ∀ n : ℕ, ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule T N))

local notation "Q" => range (mapFiltered f hf)
variable {n : ℕ} (h : (J ^ n • ⊤ : Submodule T N).restrictScalars R ≤ range f)

include h in
/-- Membership of an original vector in the image is detected after completion. -/
theorem of_mem_range_mapFiltered_iff (y : N) :
    of J N y ∈ Q ↔ y ∈ range f := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have he := f.val_mapFiltered_of_eq hf hz.symm
    rw [hx, of_apply, mkQ_apply, Submodule.Quotient.eq] at he
    simpa using (range f).add_mem (h he) (mem_range_self f z)
  · rintro ⟨x, rfl⟩
    exact ⟨of I M x, f.mapFiltered_of hf x⟩

end

variable {R S T M N : Type*} [Ring R] [CommRing S] [CommRing T] [SMul R S] [SMul R T]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    {I : Ideal S} {J : Ideal T} (f : M →ₗ[R] N)
    (hf : ∀ n : ℕ, ∀ x ∈ (I ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule T N))

local notation "Q" => range (mapFiltered f hf)
local notation "j" => LinearMap.restrictScalars R (of J N)

variable {n : ℕ} (hJ : J.FG)
    (h : (J ^ n • ⊤ : Submodule T N).restrictScalars R ≤ range f)
    (hc : (J ^ n • ⊤ : Submodule T (AdicCompletion J N)).restrictScalars R ≤
      range (mapFiltered f hf))

/-- The map to the completion induces an equivalence on cokernels
as soon as both image conditions are determined at order `n`. -/
def quotientRangeMapFilteredEquiv : (N ⧸ range f) ≃ₗ[R] (AdicCompletion J N ⧸ Q) :=
  (quotEquivOfEq _ _ (show range f = (Q).comap j by
    ext y
    exact (f.of_mem_range_mapFiltered_iff hf h y).symm)).trans
      ((j).quotientComapEquivOfSupEqTop _ (range_of_sup_eq_top_of_pow_smul_top_le hJ hc))

local notation "E" => quotientRangeMapFilteredEquiv f hf hJ h hc

@[simp] theorem quotientRangeMapFilteredEquiv_mk (y : N) :
    E (Submodule.Quotient.mk y) = Submodule.Quotient.mk (of J N y) := by
  rw [quotientRangeMapFilteredEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    quotientComapEquivOfSupEqTop_mk, restrictScalars_apply]

theorem quotientRangeMapFilteredEquiv_symm_mk_of_val_eq {x : AdicCompletion J N} {y : N}
    (hy : x.val n = Submodule.Quotient.mk y) :
    (E).symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  rw [LinearEquiv.symm_apply_eq, quotientRangeMapFilteredEquiv_mk, Submodule.Quotient.eq]
  exact sub_of_mem_of_val_eq hJ hc hy

@[simp] theorem quotientRangeMapFilteredEquiv_symm_mk_of (y : N) :
    (E).symm (Submodule.Quotient.mk (of J N y)) = Submodule.Quotient.mk y :=
  f.quotientRangeMapFilteredEquiv_symm_mk_of_val_eq hf hJ h hc rfl

end LinearMap
