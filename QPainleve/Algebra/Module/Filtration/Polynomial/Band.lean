/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Jets
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.Algebra.Module.Filtration.Band

/-! # Presentations on a half-line from one two-sided band

Relax just the opposite bounds. The resulting exhaustive filtration on
the positive lattice is shifted by `X`, with initial step the original
two-sided band. Its first jets lift inside that band. No choice of a
complement to the preceding band is needed.
-/

public noncomputable section

open scoped Pointwise
open Polynomial Module

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

section

variable (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
variable {c d : ι → ℤ}
    (hd : ∀ i : {i // 0 < b i}, c i + b i ≤ d i)
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))

local notation "pRows" => fun i : Pos ↦ positiveStep ha hs i (c i)
local notation "E" => (⨅ i : Pos, positiveStep ha hs i (c i))

private def firstJetEquiv (h : Function.Surjective fun x : M ↦ z • x) :
    (∀ i : Pos, ((pRows) i).Subquotient (z • (pRows) i)) ≃ₗ[R]
      (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i))) :=
  LinearEquiv.piCongrRight fun i ↦ by
    convert! positiveStepQuotEquiv ha hs h i (c i) 1 using 2 <;> simp

include hz hd hl in
/-- Flat first jets make multiplication by the coordinate universally
injective on the positive lattice, even without any exhaustivity. -/
theorem isPure_X_iInf_positiveStep
    [Flat R (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))] :
    (Algebra.lsmul R R ↥E z).IsPure := by
  have := Flat.of_linearEquiv (firstJetEquiv ha hs hz.2 (c := c))
  exact LinearMap.isPure_of_exact_of_flat (g :=
    (Subquotient.restriction (pRows) (fun i ↦ z • (pRows) i)).restrictScalars R)
    (fun _ _ h ↦ Subtype.ext (hz.1 (congrArg Subtype.val h)))
    (Subquotient.exact_smul_restriction (pRows) z hz.1 (.inr hz.2))
    (surjective_restriction_positiveStep ha hs hd hl hz.2)

end

variable (ha : ∀ i, Antitone (F i))
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "haPos" => (fun i (_ : 0 < b i) ↦ ha i)
local notation "hsPos" => (fun i (_ : 0 < b i) ↦ hs i)

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
variable {c d : ι → ℤ}
    (hd : ∀ i : {i // 0 < b i}, c i + b i ≤ d i)
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))
local notation "Neg" => {i // ¬0 < b i}
local notation "pRows" => fun i : Pos ↦ positiveStep haPos hsPos i (c i)
local notation "E" => (⨅ i : Pos, positiveStep haPos hsPos i (c i))
local notation "V" => fun k : ℕ ↦ intersectionStep (fun i : Neg ↦ F i)
  ((fun i : Neg ↦ c i) + k • (fun i : Neg ↦ b i))

variable [Finite {i // ¬0 < b i}] (hb : ∀ i, b i ≠ 0)
    (hx : ∀ i, ¬0 < b i → ⨆ n, F i n = ⊤)

omit [Module R[X] M] [IsScalarTower R R[X] M] [Finite {i // ¬0 < b i}] in
include ha in
private theorem monotone_opposite : Monotone (V) :=
  monotone_intersectionStep_add_nsmul (fun i : Neg ↦ ha i) (fun i : Neg ↦ le_of_not_gt i.prop) _

omit [Module R[X] M] [IsScalarTower R R[X] M] in
include ha hb hx in
private theorem iSup_opposite_eq_top : (⨆ k, (V) k) = ⊤ := by
  have hn (i : Neg) : b i < 0 := lt_of_le_of_ne (le_of_not_gt i.prop) (hb i)
  rw [iSup_intersectionStep_add_nsmul (fun i : Neg ↦ ha i) hn]
  exact iInf_eq_top.mpr fun i ↦ hx i i.prop

omit [IsScalarTower R R[X] M] [Finite {i // ¬0 < b i}] in
include hs in
private theorem mem_opposite_succ_iff (k : ℕ) (x : M) :
    z • x ∈ (V) (k + 1) ↔ x ∈ (V) k :=
  mem_intersectionStep_add_succ_nsmul_iff (T := (z • ·)) (fun i : Neg ↦ hs i) _ k x

include hz hd hl hb hx

/-- If the simultaneous band is finitely presented over the base, the
positive lattice is finitely presented over the polynomial ring exactly
when the product of the new positive intervals is finitely presented. -/
theorem finitePresentation_iInf_positiveStep_iff [FinitePresentation R (intersectionStep F c)] :
    FinitePresentation R[X] ↥E ↔
      FinitePresentation R (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i))) := by
  have : FinitePresentation R ↥(((V) 0).comap ((E).subtype.restrictScalars R)) :=
    FinitePresentation.of_equiv (M := ↥(intersectionStep F c)) (R := R)
      (N := ↥(((V) 0).comap ((E).subtype.restrictScalars R)))
      (positiveStepBandEquiv haPos hsPos c).symm
  have he : (E).restrictScalars R ≤ ⨆ k, (V) k := by
    rw [iSup_opposite_eq_top ha hb hx]
    exact le_top
  rw [finitePresentation_iInf_iff_of_band (P := pRows) (monotone_opposite ha) he
    (fun k x ↦ (mem_opposite_succ_iff hs k x.val).mp) hz.1 (.inr hz.2)
    (exists_mem_opposite_sub_mem_X_smul haPos hsPos hd hl hz.2)]
  let e := firstJetEquiv haPos hsPos hz.2 (c := c)
  exact ⟨fun _ ↦ FinitePresentation.of_equiv e, fun _ ↦ FinitePresentation.of_equiv e.symm⟩

/-- Base flatness of one two-sided band and of the positive first jets
suffices for base flatness of the entire positive lattice. -/
theorem flat_iInf_positiveStep [Flat R (intersectionStep F c)]
    [Flat R (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))] :
    Flat R ↥E := by
  have := Flat.of_linearEquiv (positiveStepBandEquiv haPos hsPos c)
  have := Flat.of_linearEquiv (firstJetEquiv haPos hsPos hz.2 (c := c))
  apply flat_iInf_of_band (P := pRows) (monotone_opposite ha)
    (fun k x ↦ mem_opposite_succ_iff hs k x.val) hz.1 (.inr hz.2)
    (exists_mem_opposite_sub_mem_X_smul haPos hsPos hd hl hz.2)
  rw [iSup_opposite_eq_top ha hb hx]
  exact le_top

end Submodule
