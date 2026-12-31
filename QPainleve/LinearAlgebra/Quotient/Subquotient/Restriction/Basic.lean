/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.IndependentLifts
public import QPainleve.LinearAlgebra.Exact.Finiteness
public import QPainleve.LinearAlgebra.Quotient.Pi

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

variable (P Q : ι → Submodule R M)

local notation "L" => (⨅ i, P i)
local notation "U" => (⨅ i, Q i)
local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (Q i))
local notation "J" => (LinearMap.piMap fun i ↦ toQuotient (P i) (Q i))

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

/-- The denominator intersection is the kernel of restriction. -/
theorem exact_inclusion_restriction (h : Q ≤ P) :
    Function.Exact (inclusion (iInf_mono h)) (restriction P Q) := by
  rw [LinearMap.exact_iff, ker_restriction, range_inclusion]

/-- Finite generation propagates without Noetherian assumptions on the
base or projectivity of the factors. -/
theorem finite_iInf_of_surjective_restriction [Module.Finite R ↥U]
    [Module.Finite R (∀ i, (P i).Subquotient (Q i))]
    (h : Q ≤ P) (hs : Function.Surjective (restriction P Q)) :
    Module.Finite R ↥L :=
  Module.Finite.of_exact (exact_inclusion_restriction P Q h) hs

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

/-- Relaxing each quotient condition enlarges the kernel of the diagonal. -/
theorem ker_pi_mkQ_le_of_le {P Q : ι → Submodule R M} (h : Q ≤ P) :
    ker (LinearMap.pi fun i ↦ mkQ (Q i)) ≤ ker (LinearMap.pi fun i ↦ mkQ (P i)) := by
  rw [← piMap_factor_comp_pi_mkQ P Q h]
  exact ker_le_ker_comp _ _

/-- Relaxing the conditions preserves surjectivity of the diagonal. -/
theorem surjective_pi_mkQ_of_le (h : Q ≤ P) (hs : Function.Surjective Δ) :
    Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  exact (Function.Surjective.piMap fun i ↦ Submodule.factor_surjective (h i)).comp hs

/-- Restriction tests exactly the same interpolation problem as the
simultaneous map on subquotients. -/
@[simp] theorem surjective_restriction_iff :
    Function.Surjective (restriction P Q) ↔ Function.Surjective (simultaneous P Q) :=
  Function.Surjective.of_comp_iff (simultaneous P Q) (mkQ_surjective _)

/-- Simultaneous restriction is onto precisely when arbitrary representatives
in the individual numerators can be interpolated by a common representative.
No ordering between the two families is required. -/
theorem surjective_simultaneous_iff_exists {P Q : ι → Submodule R M} :
    Function.Surjective (simultaneous P Q) ↔
      ∀ y : ι → M, (∀ i, y i ∈ P i) → ∃ x ∈ ⨅ i, P i, ∀ i, x - y i ∈ Q i := by
  rw [← surjective_restriction_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx⟩ := h (fun i ↦ Quotient.mk (⟨y i, hy i⟩ : P i))
    refine ⟨x.val, x.prop, fun i ↦ ?_⟩
    have hi := congrFun hx i
    rwa [restriction_apply, mk_eq_mk_iff] at hi
  · intro h y
    choose z hz using fun i ↦ Quotient.mk_surjective _ (y i)
    obtain ⟨x, hx, he⟩ := h (fun i ↦ (z i).val) fun i ↦ (z i).prop
    refine ⟨⟨x, hx⟩, funext fun i ↦ ?_⟩
    rw [restriction_apply, ← hz, mk_eq_mk_iff]
    exact he i

/-- Once every tuple lifts modulo the numerators, lifting modulo the
denominators amounts to solving the simultaneous problem in the interval. -/
theorem surjective_pi_mkQ_iff (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    Function.Surjective Δ ↔ Function.Surjective (simultaneous P Q) := by
  have he := (cokernelEquiv P Q h hs).toEquiv.subsingleton_congr
  rw [Quotient.subsingleton_iff, Quotient.subsingleton_iff, range_eq_top, range_eq_top] at he
  rw [← he, surjective_restriction_iff]

/-- Surjectivity modulo the denominators solves the simultaneous lifting
problem for every family of larger numerators. -/
theorem surjective_simultaneous_of_surjective_pi_mkQ (h : Q ≤ P) (hs : Function.Surjective Δ) :
    Function.Surjective (simultaneous P Q) :=
  (surjective_pi_mkQ_iff P Q h (surjective_pi_mkQ_of_le P Q h hs)).mp hs

/-- The diagonal at the tighter bound supplies all simultaneous lifts on
the looser intersection, without any finiteness hypothesis. -/
theorem surjective_restriction_of_surjective_pi_mkQ (h : Q ≤ P)
    (hs : Function.Surjective Δ) : Function.Surjective (restriction P Q) :=
  (surjective_restriction_iff P Q).mpr (surjective_simultaneous_of_surjective_pi_mkQ P Q h hs)

/-- A surjective diagonal provides independent lifts in every larger family
of numerators, including for infinite families. -/
theorem independentLifts_of_surjective_pi_mkQ (h : Q ≤ P) (hs : Function.Surjective Δ) :
    IndependentLifts P Q :=
  independentLifts_of_surjective P Q (surjective_simultaneous_of_surjective_pi_mkQ P Q h hs)

/-- The cokernel comparison commutes with the quotient projections. -/
theorem cokernelEquiv_comp_mkQ (h : Q ≤ P)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    (cokernelEquiv P Q h hs).toLinearMap ∘ₗ (LinearMap.range (restriction P Q)).mkQ =
      (LinearMap.range Δ).mkQ ∘ₗ J := by
  ext y
  exact cokernelEquiv_mk P Q h hs y

/-- Finiteness of the larger intersection and of the smaller diagonal's
cokernel already forces the full product of intervals to be finite. -/
theorem finite_pi_of_le {P Q : ι → Submodule R M} (h : P ≤ Q)
    [Module.Finite R (ker (LinearMap.pi fun i ↦ mkQ (Q i)))]
    [IsNoetherian R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))] :
    Module.Finite R (∀ i, (Q i).Subquotient (P i)) := by
  let D := LinearMap.pi fun i ↦ mkQ (P i)
  let p := LinearMap.piMap fun i ↦ factor (h i)
  have : Module.Finite R (ker (p ∘ₗ D)) := by
    rw [show p ∘ₗ D = (LinearMap.pi fun i ↦ mkQ (Q i)) from piMap_factor_comp_pi_mkQ Q P h]
    infer_instance
  have := ((D).exact_kerCompToKer_kerToCoker p).moduleFinite
  exact Module.Finite.equiv (kerPiFactorEquiv Q P h)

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
  have hs : Function.Surjective p := Function.Surjective.piMap fun i ↦ factor_surjective (h i)
  have he : LinearMap.range ((Δ).cokerToCokerComp p) = ⊤ := by
    apply range_eq_top.mpr
    refine Function.Surjective.of_comp (g := (LinearMap.range (Δ)).mkQ) ?_
    simpa only [Function.comp_def, mkQ_apply, cokerToCokerComp_mk] using
      ((LinearMap.range (p ∘ₗ Δ)).mkQ_surjective.comp hs)
  have : Module.Finite R (LinearMap.range ((Δ).cokerToCokerComp p)) := by
    rw [he]
    infer_instance
  exact finite_cokernel_of_comp _ p

end Submodule.Subquotient
