/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Translate
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Projective
import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Basic

/-! # The polynomial lattice at arbitrary bounds from one surjective diagonal -/

public section

open scoped Pointwise
open Polynomial Module

open Submodule

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (F i))
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}
local notation "haPos" => (fun i (_ : 0 < b i) ↦ ha i)
local notation "hsPos" => (fun i (_ : 0 < b i) ↦ hs i)

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    (hb : ∀ i, b i ≠ 0) {d : ι → ℤ}
    (hD : Function.Surjective (filtrationDiagonal F d))

section

variable (ha' : ∀ i, 0 < b i → Antitone (F i))
    (hs' : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    {e : {i // 0 < b i} → ℤ}
    (hpos : Function.Surjective (filtrationDiagonal (fun i : {i // 0 < b i} ↦ F i) e))

include hz hpos

/-- A surjective diagonal on the positive rows gives simultaneous first jets
at every positive cut. -/
theorem surjective_restriction_positiveStep_of_diagonal [Finite Pos] (a : Pos → ℤ) :
    Function.Surjective (Subquotient.restriction (fun i ↦ positiveStep ha' hs' i (a i))
      (fun i ↦ z • positiveStep ha' hs' i (a i))) := by
  obtain ⟨c, n, -, hd, -, hl, hk⟩ :=
    exists_surjective_simultaneous_of_filtrationDiagonal (b := fun i : Pos ↦ b i)
      (fun i ↦ ha' i i.prop) hpos (fun i ↦ a i.val)
  obtain ⟨he, h⟩ := add_le_and_surjective_simultaneous_add_zsmul
    (fun i : Pos ↦ hs' i i.prop) hz hd hl n
  have ea : a = c + (n : ℤ) • (fun i : Pos ↦ b i) :=
    funext fun i ↦ (hk ⟨i, i.prop⟩).symm
  subst a
  exact surjective_restriction_positiveStep_of_positive ha' hs'
    (fun i ↦ he ⟨i, i.prop⟩) h hz.2

/-- For any positive bounds the quotient by `X ^ k` is determined by the
weighted jets, with the representative in each row given by restriction.
One surjective diagonal at an unrelated cut suffices. -/
theorem existsUnique_positiveStepJetEquiv_of_diagonal [Finite Pos] (a : Pos → ℤ) (k : ℕ) :
    ∃! e : QuotSMulTop (z ^ k) ↥(⨅ i : Pos, positiveStep ha' hs' i (a i)) ≃ₗ[R]
        ∀ i : Pos, (F i (a i)).Subquotient (F i (a i + k • b i)),
      ∀ x : ↥(⨅ i : Pos, positiveStep ha' hs' i (a i)), ∀ i : Pos,
        e (Submodule.Quotient.mk x) i =
          Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha' hs').mp ((mem_iInf _).mp x.prop i)⟩ :
            F i (a i)) := by
  have hr := surjective_restriction_positiveStep_of_diagonal hz ha' hs' hpos a
  refine ⟨positiveStepJetEquiv ha' hs' hz hr k,
    positiveStepJetEquiv_mk ha' hs' hz hr k, ?_⟩
  intro e h'
  apply LinearEquiv.toLinearMap_injective
  let L := ⨅ i : Pos, positiveStep ha' hs' i (a i)
  refine Submodule.quot_hom_ext (p := (z ^ k • (⊤ : Submodule R[X] ↥L)).restrictScalars R)
    e.toLinearMap (positiveStepJetEquiv ha' hs' hz hr k).toLinearMap ?_
  intro x
  exact funext fun i ↦ (h' x i).trans (positiveStepJetEquiv_mk ha' hs' hz hr k x i).symm

end

variable [Finite ι] [Module.Finite R (intersectionStep F d)] [Projective R (intersectionStep F d)]
    (hf : ∀ i, 0 < b i → ∀ j < d i, Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, 0 < b i → ∀ j < d i, Projective R ((F i j).Subquotient (F i (j + 1))))

include hz hb hD hf hp

/-- A single surjective diagonal with finite projective kernel suffices
for every positive cut. Only the positive grades below the reference cut have
to be finite projective. The opposite rows alone have to be exhaustive.
The coordinate acts injectively even after arbitrary base change. -/
theorem finitePresentation_and_flat_iInf_positiveStep_of_diagonal
    (hx : ∀ i, ¬0 < b i → ⨆ n, F i n = ⊤) (a : Pos → ℤ) :
    FinitePresentation R[X] ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      Flat R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      (Algebra.lsmul R R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) z).IsPure := by
  obtain ⟨c, n, hcd, hd, hpos, hl, hk⟩ :=
    exists_surjective_simultaneous_of_filtrationDiagonal ha hD a
  have ht (i j) (_ : c i ≤ j) (_ : j < d i) : F i (j + 1) ≤ F i j := ha i (by omega)
  have := finite_intersectionStep_of_surjective ht hcd hD inferInstance
    (fun i j hj ↦ hf i (hpos i j hj) j hj.2)
  have := projective_intersectionStep_of_surjective ht hcd hD inferInstance
    (fun i j hj ↦ hp i (hpos i j hj) j hj.2)
  have := finitePresentation_of_projective R (intersectionStep F c)
  have hle (i : Pos) := le_add_of_nonneg_right (a := c i) i.prop.le
  have fin (i : Pos) : Module.Finite R ((F i (c i)).Subquotient (F i (c i + b i))) :=
    finite_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hle i)
      (fun j _ hj ↦ hf i i.prop j (hj.trans_le (hd i)))
  have proj (i : Pos) : Projective R ((F i (c i)).Subquotient (F i (c i + b i))) :=
    projective_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hle i)
      (fun j _ hj ↦ hp i i.prop j (hj.trans_le (hd i)))
  have := finitePresentation_of_projective R
    (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))
  exact finitePresentation_and_flat_iInf_positiveStep_of_translate ha hs hz hd hl hb hx a n hk

end QPainleve
