/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Pair.Basic
public import QPainleve.LinearAlgebra.Finsupp.Quotient
public import QPainleve.LinearAlgebra.Finsupp.Finite

/-! # Diagonals with two support conditions in a common coordinate system -/

public noncomputable section

open LinearMap Finsupp

namespace Submodule

variable {ι J R M V : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    {P : ι → Submodule R M} {a b : ι} (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)
    (e : M ≃ₗ[R] (J →₀ V)) {s t : Set J}
    (ha : (P a).map e.toLinearMap = supported V R s)
    (hb : (P b).map e.toLinearMap = supported V R t)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))

/-- The diagonal kernel consists of coefficients in the overlap.
The two support conditions may even be on the same component. -/
def kerPiMkQEquivSupported (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)
    (ha : (P a).map e.toLinearMap = supported V R s)
    (hb : (P b).map e.toLinearMap = supported V R t) :
    ker D ≃ₗ[R] ((s ∩ t : Set J) →₀ V) :=
  e.ofSubmodules _ (supported V R (s ∩ t)) (by
    rw [ker_pi_mkQ_of_pair P ht, map_inf _ e.injective, ha, hb, supported_inter]) ≪≫ₗ
    supportedEquivFinsupp _

@[simp] theorem kerPiMkQEquivSupported_apply (x : ker D) (j : (s ∩ t : Set J)) :
    kerPiMkQEquivSupported e ht ha hb x j = e x j := by
  rw [kerPiMkQEquivSupported, LinearEquiv.trans_apply]
  exact congrArg (fun y : J →₀ V ↦ y j.val) (LinearEquiv.ofSubmodules_apply _ _ _)

/-- Lift overlap coordinates by extending by zero and returning to the given module. -/
@[simp] theorem kerPiMkQEquivSupported_symm_apply [DecidablePred (· ∈ s ∩ t)]
    (x : (s ∩ t : Set J) →₀ V) :
    ((kerPiMkQEquivSupported e ht ha hb).symm x).val = e.symm x.extendDomain := by
  rw [kerPiMkQEquivSupported, LinearEquiv.symm_trans_apply, LinearEquiv.ofSubmodules_symm_apply,
    supportedEquivFinsupp_symm_apply_coe]

/-- The cokernel consists of the coordinates in the gap left uncovered by
the two supports. The complement is specified as a set to allow direct
use of a standard interval as the index type. -/
def cokernelPiMkQEquivSupported (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)
    (ha : (P a).map e.toLinearMap = supported V R s)
    (hb : (P b).map e.toLinearMap = supported V R t) {u : Set J} (hu : IsCompl (s ∪ t) u) :
    ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ≃ₗ[R] (u →₀ V) :=
  cokernelPiMkQEquivOfPair P hab ht ≪≫ₗ
    Quotient.equiv _ (supported V R (s ∪ t)) e (by rw [map_sup, ha, hb, supported_union]) ≪≫ₗ
    quotientSupportedEquiv hu

/-- At every missing coordinate the obstruction is second minus first. -/
@[simp] theorem cokernelPiMkQEquivSupported_mk_apply {u : Set J} (hu : IsCompl (s ∪ t) u)
    (x : ι → M) (j : u) :
    cokernelPiMkQEquivSupported e hab ht ha hb hu
      (Quotient.mk fun i ↦ Quotient.mk (x i)) j = e (x b) j - e (x a) j := by
  rw [cokernelPiMkQEquivSupported, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    cokernelPiMkQEquivOfPair_mk, Quotient.equiv_apply]
  exact (quotientSupportedEquiv_mk_apply (R := R) hu (e (x b - x a)) j).trans
    (by rw [map_sub]; rfl)

/-- Lift a gap class by zero extension and place it in the second residue. -/
@[simp] theorem cokernelPiMkQEquivSupported_symm_apply [DecidableEq ι] {u : Set J}
    (hu : IsCompl (s ∪ t) u) [DecidablePred (· ∈ u)] (x : u →₀ V) :
    (cokernelPiMkQEquivSupported e hab ht ha hb hu).symm x =
      Quotient.mk (fun i ↦ (Quotient.mk ((Pi.single b (e.symm x.extendDomain) : ι → M) i))) := by
  apply (cokernelPiMkQEquivSupported e hab ht ha hb hu).symm_apply_eq.mpr
  ext j
  rw [cokernelPiMkQEquivSupported_mk_apply]
  simp [hab, Finsupp.extendDomain_apply, j.property]

include ht ha hb

/-- For nonzero finite coefficients, finite generation of the intersection
is exactly finiteness of the overlap, ruling out a whole infinite tail. -/
theorem finite_ker_pi_mkQ_iff_of_supported [Nontrivial V] [Module.Finite R V] :
    Module.Finite R (ker D) ↔ (s ∩ t).Finite :=
  (kerPiMkQEquivSupported e ht ha hb).finite_iff_of_finsupp.trans Set.finite_coe_iff

include hab in
/-- The analogous test for finite cokernel uses the uncovered positions. -/
theorem finite_cokernel_pi_mkQ_iff_of_supported [Nontrivial V] [Module.Finite R V] :
    Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ↔ (s ∪ t)ᶜ.Finite :=
  (cokernelPiMkQEquivSupported e hab ht ha hb isCompl_compl).finite_iff_of_finsupp.trans
    Set.finite_coe_iff

end Submodule
