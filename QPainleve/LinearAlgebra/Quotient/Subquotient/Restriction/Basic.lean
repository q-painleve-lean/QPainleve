/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.IndependentLifts
public import QPainleve.Algebra.Module.LinearMap.Index
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Comparing simultaneous quotient conditions

Let Qᵢ ≤ Pᵢ. Compare the diagonal modulo the Qᵢ with the map
from the intersection of the Pᵢ to the product of Pᵢ / Qᵢ.
Their kernels agree under inclusion. When the diagonal modulo the Pᵢ
is surjective, the comparison also identifies their cokernels.
-/

public noncomputable section

namespace Submodule.Subquotient

open LinearMap

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- View the class of an element of P modulo Q inside M / Q. -/
def toQuotient (P Q : Submodule R M) : P.Subquotient Q →ₗ[R] M ⧸ Q :=
  mapQ _ _ P.subtype le_rfl

@[simp] theorem toQuotient_mk (P Q : Submodule R M) (x : P) :
    toQuotient P Q (Quotient.mk x) = Quotient.mk x.val := by rfl

theorem toQuotient_injective (P Q : Submodule R M) : Function.Injective (toQuotient P Q) :=
  (mapQ_injective_iff _ Q P.subtype le_rfl).mpr le_rfl

variable (P Q : ι → Submodule R M)

local notation "L" => (⨅ i, P i)
local notation "U" => (⨅ i, Q i)
local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (Q i))
local notation "J" => (LinearMap.piMap fun i ↦ toQuotient (P i) (Q i))

/-- The kernel of the product of quotient projections consists of the
individual intervals. -/
noncomputable def kerPiFactorEquiv (h : Q ≤ P) :
    ↥(ker (LinearMap.piMap fun i ↦ factor (h i))) ≃ₗ[R] ∀ i, (P i).Subquotient (Q i) := by
  refine (kerPiMapEquiv _).trans (LinearEquiv.piCongrRight fun i ↦
    (LinearEquiv.ofEq _ _ ?_).trans ((P i).quotientComapSubtypeEquivMapMkQ (Q i)).symm)
  rw [factor, ker_mapQ, comap_id]

@[simp] theorem toQuotient_kerPiFactorEquiv (h : Q ≤ P)
    (x : ↥(ker (LinearMap.piMap fun i ↦ factor (h i)))) (i : ι) :
    toQuotient (P i) (Q i) (kerPiFactorEquiv P Q h x i) = x.val i := by
  let e := (P i).quotientComapSubtypeEquivMapMkQ (Q i)
  have he (z : (P i).Subquotient (Q i)) : toQuotient (P i) (Q i) z = (e z).val := by
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
    exact (coe_quotientComapSubtypeEquivMapMkQ_mk _ _ y).symm
  rw [he]
  simp [kerPiFactorEquiv, e]

/-- The diagonal on the common numerator, with values in the individual
subquotients. Passing to the quotient by its kernel gives `simultaneous`. -/
def restriction : ↥L →ₗ[R] ∀ i, (P i).Subquotient (Q i) :=
  simultaneous P Q ∘ₗ ((U).comap (L).subtype).mkQ

@[simp] theorem restriction_apply (x : ↥L) (i : ι) :
    restriction P Q x i = Quotient.mk (⟨x.val, (mem_iInf P).mp x.property i⟩ : P i) :=
  simultaneous_mk P Q x i

@[simp] theorem ker_restriction : ker (restriction P Q) = (U).comap (L).subtype := by
  rw [restriction, ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (simultaneous_injective P Q)),
    ker_mkQ]

/-- The comparison square is a pullback. -/
theorem exact_restriction (h : Q ≤ P) :
    Function.Exact ((L).subtype.prod (restriction P Q)) ((Δ).coprod (-J)) := by
  rintro ⟨x, y⟩
  rw [coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro he
    have hx : x ∈ L := by
      refine (mem_iInf _).mpr fun i ↦ ?_
      obtain ⟨z, hz⟩ := Quotient.mk_surjective _ (y i)
      have hi := congrFun he i
      change Quotient.mk x = toQuotient (P i) (Q i) (y i) at hi
      rw [← hz, toQuotient_mk, Quotient.eq] at hi
      exact ((P i).sub_mem_iff_left z.property).mp (h i hi)
    refine ⟨⟨x, hx⟩, Prod.ext rfl (funext fun i ↦ ?_)⟩
    apply toQuotient_injective (P i) (Q i)
    change toQuotient (P i) (Q i) (restriction P Q ⟨x, hx⟩ i) = _
    rw [restriction_apply, toQuotient_mk]
    exact congrFun he i
  · rintro ⟨z, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    funext i
    simp

/-- A common representative modulo the numerators leaves a tuple of
residual classes in the subquotients. -/
theorem surjective_coprod_toQuotient
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    Function.Surjective ((Δ).coprod (-J)) := by
  intro y
  choose z hz using fun i ↦ Quotient.mk_surjective (Q i) (y i)
  obtain ⟨x, hx⟩ := hs (fun i ↦ Quotient.mk (z i))
  have hm (i : ι) : x - z i ∈ P i := (Quotient.eq _).mp (congrFun hx i)
  refine ⟨(x, fun i ↦ Quotient.mk (⟨_, hm i⟩ : P i)), funext fun i ↦ ?_⟩
  simp [← hz]

/-- A surjective diagonal modulo the numerators permits computing the full
cokernel modulo the denominators on the smaller interval. -/
def cokernelEquiv (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    ((∀ i, (P i).Subquotient (Q i)) ⧸ LinearMap.range (restriction P Q)) ≃ₗ[R]
      (∀ i, M ⧸ Q i) ⧸ LinearMap.range Δ :=
  (exact_restriction P Q h).quotientRangeLinearEquiv (surjective_coprod_toQuotient P Q hs)

@[simp] theorem cokernelEquiv_mk (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    (y : ∀ i, (P i).Subquotient (Q i)) :
    cokernelEquiv P Q h hs (Quotient.mk y) = Quotient.mk (fun i ↦ toQuotient (P i) (Q i) (y i)) :=
  Function.Exact.quotientRangeLinearEquiv_mk _ _ _

/-- Relaxing each quotient condition gives the looser diagonal. -/
@[simp] theorem piMap_factor_comp_pi_mkQ (h : Q ≤ P) :
    (LinearMap.piMap fun i ↦ factor (h i)) ∘ₗ Δ = LinearMap.pi fun i ↦ (P i).mkQ := by
  rfl

/-- Relaxing the conditions preserves surjectivity of the diagonal. -/
theorem surjective_pi_mkQ_of_le (h : Q ≤ P) (hs : Function.Surjective Δ) :
    Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  exact (Function.Surjective.piMap fun i ↦ Submodule.factor_surjective (h i)).comp hs

/-- Once every tuple lifts modulo the numerators, lifting modulo the
denominators amounts to solving the simultaneous problem in the interval. -/
theorem surjective_pi_mkQ_iff (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    Function.Surjective Δ ↔ Function.Surjective (simultaneous P Q) := by
  have he := (cokernelEquiv P Q h hs).toEquiv.subsingleton_congr
  rw [Quotient.subsingleton_iff, Quotient.subsingleton_iff, range_eq_top, range_eq_top] at he
  rw [← he, restriction]
  exact ⟨fun h ↦ Function.Surjective.of_comp h,
    fun h ↦ h.comp (mkQ_surjective _)⟩

/-- A surjective diagonal provides independent lifts in every larger family
of numerators, including for infinite families. -/
theorem independentLifts_of_surjective_pi_mkQ (h : Q ≤ P) (hs : Function.Surjective Δ) :
    IndependentLifts P Q :=
  independentLifts_of_surjective P Q
    ((surjective_pi_mkQ_iff P Q h (surjective_pi_mkQ_of_le P Q h hs)).mp hs)

/-- The cokernel comparison commutes with the quotient projections. -/
theorem cokernelEquiv_comp_mkQ (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    (cokernelEquiv P Q h hs).toLinearMap ∘ₗ (LinearMap.range (restriction P Q)).mkQ =
      (LinearMap.range Δ).mkQ ∘ₗ J := by
  ext y
  exact cokernelEquiv_mk P Q h hs y

/-- A finite cokernel and finite coordinate intervals give a finite
cokernel for the tighter family. -/
theorem finite_cokernel_pi_mkQ (h : Q ≤ P)
    (hq : Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ)))
    [Module.Finite R (∀ i, (P i).Subquotient (Q i))] :
    Module.Finite R ((∀ i, M ⧸ Q i) ⧸ LinearMap.range Δ) := by
  let p := LinearMap.piMap fun i ↦ factor (h i)
  have : Module.Finite R p.ker := Module.Finite.equiv (kerPiFactorEquiv P Q h).symm
  have hc : Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (p ∘ₗ Δ)) := by
    rw [piMap_factor_comp_pi_mkQ P Q h]
    exact hq
  exact finite_cokernel_of_comp_surjective _ p
    (Function.Surjective.piMap fun i ↦ factor_surjective (h i))

/-- If the intersection at the tighter bound and the interval target
are respectively finite and Noetherian then the looser intersection is finite. -/
theorem finite_iInf_of_subquotient (h : Q ≤ P) [Module.Finite R ↥(⨅ i, Q i)]
    [IsNoetherian R (∀ i, (P i).Subquotient (Q i))] :
    Module.Finite R ↥(⨅ i, P i) := by
  have := Module.Finite.of_injective _ (simultaneous_injective P Q)
  have := Module.Finite.equiv
    (comapSubtypeEquivOfLe (show (⨅ i, Q i) ≤ ⨅ i, P i from iInf_mono h)).symm
  exact Module.Finite.of_submodule_quotient ((⨅ i, Q i).comap (⨅ i, P i).subtype)

end Submodule.Subquotient
