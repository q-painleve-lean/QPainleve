/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Powers

/-! # All weighted jets from a single band of simultaneous interpolation -/

public noncomputable section

open scoped Pointwise
open Polynomial

open Submodule

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)

/-- A band on just the positive rows suffices to interpolate first jets. -/
theorem surjective_restriction_positiveStep_of_positive
    {a e : Pos → ℤ} (he : ∀ i : Pos, a i + b i ≤ e i)
    (h : Function.Surjective (Subquotient.simultaneous (fun i : Pos ↦ F i (a i))
      (fun i ↦ F i (e i)))) (hz : Function.Surjective fun x : M ↦ z • x) :
    Function.Surjective (Subquotient.restriction (fun i ↦ positiveStep ha hs i (a i))
      (fun i ↦ z • positiveStep ha hs i (a i))) := by
  rw [Subquotient.surjective_restriction_iff, Subquotient.surjective_simultaneous_iff_exists]
  intro y
  obtain ⟨x, hx, hxy⟩ := Subquotient.surjective_simultaneous_iff_exists.mp h
    (fun i ↦ ⟨(y i).val, (mem_positiveStep ha hs).mp (y i).prop⟩)
  refine ⟨x, (mem_iInf _).mpr fun i ↦ (mem_positiveStep ha hs).mpr ((mem_iInf _).mp hx i),
    fun i ↦ ?_⟩
  rw [X_smul_positiveStep ha hs hz, mem_positiveStep]
  exact ha i i.prop (he i) (hxy i)

/-- On one row, reducing a step modulo the image of the `k`th power
of the coordinate computes the interval of width `k * b i` over the base. -/
def positiveStepQuotEquiv (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) :
    (positiveStep ha hs i n).Subquotient (z ^ k • positiveStep ha hs i n) ≃ₗ[R]
      (F i n).Subquotient (F i (n + k • b i)) :=
  subquotientEquivOfEq ((z ^ k • positiveStep ha hs i n).restrictScalars R)
    ((positiveStep ha hs i n).restrictScalars R) _ _
    (by rw [X_pow_smul_positiveStep ha hs h, restrictScalars_positiveStep])
    (restrictScalars_positiveStep ha hs i n)

@[simp]
theorem positiveStepQuotEquiv_mk (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) (x : positiveStep ha hs i n) :
    positiveStepQuotEquiv ha hs h i n k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp x.prop⟩ : F i n) :=
  subquotientEquivOfEq_mk _ _ _ _ _ _ _

@[simp]
theorem positiveStepQuotEquiv_symm_mk (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) (x : F i n) :
    (positiveStepQuotEquiv ha hs h i n k).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mpr x.prop⟩ :
        positiveStep ha hs i n) :=
  subquotientEquivOfEq_symm_mk _ _ _ _ _ _ _

/-- Multiplication by the coordinate identifies consecutive period quotients
along a positive row. -/
def positiveStepPeriodShiftEquiv (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) :
    (F i n).Subquotient (F i (n + b i)) ≃ₗ[R]
      (F i (n + b i)).Subquotient (F i (n + b i + b i)) :=
  let g := (LinearMap.lsmul R[X] M z).restrictScalars R
  (subquotientEquivOfEq _ _ _ _
    (SetLike.ext fun x ↦ (hs i i.prop (n + b i) x).symm)
    (SetLike.ext fun x ↦ (hs i i.prop n x).symm)).trans
    (g.comapSubquotientEquivOfSurjective (show Function.Surjective g from h)
      (F i (n + b i + b i)) (F i (n + b i)))

@[simp]
theorem positiveStepPeriodShiftEquiv_mk (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (x : F i n) :
    positiveStepPeriodShiftEquiv hs h i n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨z • x.val, (hs i i.prop n x.val).mpr x.prop⟩ : F i (n + b i)) := by
  rw [positiveStepPeriodShiftEquiv, LinearEquiv.trans_apply, subquotientEquivOfEq_mk,
    LinearMap.comapSubquotientEquivOfSurjective_apply]
  rfl

/-- Reducing a row to a smaller order commutes with its interval identification. -/
@[simp] theorem positiveStepQuotEquiv_factor (h : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) {k l : ℕ} (hkl : k ≤ l)
    (x : (positiveStep ha hs i n).Subquotient (z ^ l • positiveStep ha hs i n)) :
    positiveStepQuotEquiv ha hs h i n k
        (factor (comap_mono (pow_smul_antitone (r := z) (positiveStep ha hs i n) hkl)) x) =
      factor (comap_mono (ha i i.prop (add_le_add_right
        (nsmul_le_nsmul_left i.prop.le hkl) n))) (positiveStepQuotEquiv ha hs h i n l x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (positiveStepQuotEquiv_mk ha hs h i n k y).trans
    (congrArg (factor _) (positiveStepQuotEquiv_mk ha hs h i n l y).symm)

variable {c : {i // 0 < b i} → ℤ}
local notation "P" => fun i : Pos ↦ positiveStep ha hs i (c i)
local notation "E" => (⨅ i : Pos, positiveStep ha hs i (c i))

variable (hl : Function.Surjective (Subquotient.restriction
    (fun i ↦ positiveStep ha hs i (c i)) (fun i ↦ (X : R[X]) • positiveStep ha hs i (c i))))

/-- Simultaneous interpolation of first jets, identifies the coordinate-adic quotient
of the positive lattice with the product of weighted intervals at every order. -/
def positiveStepJetEquiv (k : ℕ) :
    QuotSMulTop (z ^ k) ↥E ≃ₗ[R] ∀ i : Pos,
      (F i (c i)).Subquotient (F i (c i + k • b i)) :=
  ((Subquotient.quotSMulTopEquivPi (P) z hz.1 (.inr hz.2) hl k).restrictScalars R).trans
      (LinearEquiv.piCongrRight fun i ↦ positiveStepQuotEquiv ha hs hz.2 i (c i) k)

@[simp]
theorem positiveStepJetEquiv_mk (k : ℕ) (x : ↥E) (i : Pos) :
    positiveStepJetEquiv ha hs hz hl k (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp ((mem_iInf _).mp x.prop i)⟩ :
        F i (c i)) := by
  change positiveStepQuotEquiv ha hs hz.2 i (c i) k
    (Subquotient.quotSMulTopEquivPi (P) z hz.1 (.inr hz.2) hl k (Submodule.Quotient.mk x) i) = _
  rw [Subquotient.quotSMulTopEquivPi_mk]
  exact positiveStepQuotEquiv_mk ha hs hz.2 i (c i) k _

include hz hl in
/-- Simultaneous first-jet lifting determines a unique equivalence at every
order that restricts representatives to each positive row. -/
theorem existsUnique_positiveStepJetEquiv (k : ℕ) :
    ∃! e : QuotSMulTop (z ^ k) ↥E ≃ₗ[R] ∀ i : Pos,
        (F i (c i)).Subquotient (F i (c i + k • b i)),
      ∀ x : ↥E, ∀ i : Pos, e (Submodule.Quotient.mk x) i =
        Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp ((mem_iInf _).mp x.prop i)⟩ :
          F i (c i)) := by
  refine ⟨positiveStepJetEquiv ha hs hz hl k,
    positiveStepJetEquiv_mk ha hs hz hl k, ?_⟩
  intro e h'
  apply LinearEquiv.toLinearMap_injective
  refine Submodule.quot_hom_ext (p := (z ^ k • (⊤ : Submodule R[X] ↥E)).restrictScalars R)
    e.toLinearMap (positiveStepJetEquiv ha hs hz hl k).toLinearMap ?_
  intro x
  exact funext fun i ↦ (h' x i).trans (positiveStepJetEquiv_mk ha hs hz hl k x i).symm

/-- Truncating a jet of the lattice truncates every weighted row interval. -/
@[simp] theorem positiveStepJetEquiv_factor {k l : ℕ} (hkl : k ≤ l)
    (x : QuotSMulTop (z ^ l) ↥E) (i : Pos) :
    positiveStepJetEquiv ha hs hz hl k
        (factor (pow_smul_antitone (r := z) (⊤ : Submodule R[X] ↥E) hkl) x) i =
      factor (comap_mono (ha i i.prop (add_le_add_right
        (nsmul_le_nsmul_left i.prop.le hkl) (c i)))) (positiveStepJetEquiv ha hs hz hl l x i) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (positiveStepJetEquiv_mk ha hs hz hl k y i).trans
    (congrArg (factor _) (positiveStepJetEquiv_mk ha hs hz hl l y i).symm)

end QPainleve
