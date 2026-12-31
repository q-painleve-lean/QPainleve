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
import Mathlib.Algebra.Order.Archimedean.Basic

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

variable [Finite ι] [Module.Finite R (intersectionStep F d)] [Projective R (intersectionStep F d)]
    (hf : ∀ i, 0 < b i → ∀ j, d i - b i ≤ j → j < d i →
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, 0 < b i → ∀ j, d i - b i ≤ j → j < d i →
      Projective R ((F i j).Subquotient (F i (j + 1))))

include hz hb hD hf hp

/-- A single surjective diagonal with finite projective kernel suffices
for every positive cut. Only one period of grades below the reference cut
on each positive row has to be finite projective. The opposite rows alone have to be exhaustive.
The coordinate acts injectively even after arbitrary base change. -/
theorem finitePresentation_and_flat_iInf_positiveStep_of_diagonal
    (hx : ∀ i, ¬0 < b i → ⨆ n, F i n = ⊤) (a : Pos → ℤ) :
    FinitePresentation R[X] ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      Flat R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      (Algebra.lsmul R R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) z).IsPure := by
  have grade (i : ι) (hi : 0 < b i) (j : ℤ) :
      Module.Finite R ((F i j).Subquotient (F i (j + 1))) ∧
        Projective R ((F i j).Subquotient (F i (j + 1))) := by
    obtain ⟨k, ⟨hlo, hhi⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hi j (d i - b i)
    rw [sub_add_cancel] at hhi
    let T := LinearEquiv.ofBijective ((LinearMap.lsmul R[X] M z).restrictScalars R) hz
    have ht (m : ℤ) : (F i m).map (T ^ k).toLinearMap = F i (m + k • b i) :=
      TauCeti.zpow_smul_eq_add_zsmul (g := T) (c := F i) (map_lsmul_X_eq_add hs hz i) k m
    let e := Subquotient.congr (T ^ k) (ht j) ((ht (j + 1)).trans
      (congrArg (F i) (add_right_comm j 1 (k • b i))))
    have := hf i hi _ hlo hhi
    have := hp i hi _ hlo hhi
    exact ⟨Module.Finite.equiv e.symm, Projective.of_equiv e.symm⟩
  obtain ⟨c, n, hcd, hd, hpos, hl, hk⟩ :=
    exists_surjective_simultaneous_of_filtrationDiagonal haPos hD a
  have ht (i j) (_ : c i ≤ j) (_ : j < d i) : F i (j + 1) ≤ F i j := ha i (by omega)
  have := finite_intersectionStep_of_surjective ht hcd hD inferInstance
    (fun i j hj ↦ (grade i (hpos i j hj) j).1)
  have := projective_intersectionStep_of_surjective ht hcd hD inferInstance
    (fun i j hj ↦ (grade i (hpos i j hj) j).2)
  have := finitePresentation_of_projective R (intersectionStep F c)
  have hle (i : Pos) := le_add_of_nonneg_right (a := c i) i.prop.le
  have fin (i : Pos) : Module.Finite R ((F i (c i)).Subquotient (F i (c i + b i))) :=
    finite_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hle i)
      (fun j _ _ ↦ (grade i i.prop j).1)
  have proj (i : Pos) : Projective R ((F i (c i)).Subquotient (F i (c i + b i))) :=
    projective_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hle i)
      (fun j _ _ ↦ (grade i i.prop j).2)
  have := finitePresentation_of_projective R
    (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))
  exact finitePresentation_and_flat_iInf_positiveStep_of_translate ha hs hz hd hl hb hx a n hk

end QPainleve
