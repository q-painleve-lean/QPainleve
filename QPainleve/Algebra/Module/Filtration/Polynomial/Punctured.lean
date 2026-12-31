/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Diagonal
public import QPainleve.Algebra.Module.Filtration.Localization
public import QPainleve.RingTheory.Flat.Polynomial.Localization
import QPainleve.RingTheory.Flat.Polynomial.Extension
import QPainleve.RingTheory.Flat.Polynomial.Twisted.Away
import QPainleve.RingTheory.Flat.ScalarTower
import QPainleve.RingTheory.Pure.Localization
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic

/-! # The polynomial lattice and its punctured module -/

public section

open Polynomial Module TensorProduct

namespace Submodule

universe u

variable {R : Type u} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    (L : Submodule R[X] M) [FinitePresentation R[X] L] [Flat R L]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) L.subtype]
    (B : Type*) [CommRing B] [Algebra R[X] B] [IsLocalization.Away (X : R[X]) B]
    [Module B M] [IsScalarTower R[X] B M]

local notation "z" => (X : R[X])

include L in
/-- Inverting the coordinate preserves finite presentation and base flatness. -/
theorem finitePresentation_and_flat_localization_X :
    FinitePresentation B M ∧ Flat R M :=
  ⟨FinitePresentation.of_isBaseChange L.subtype
      (IsLocalizedModule.isBaseChange (Submonoid.powers z) B _),
    Flat.of_isLocalizedModule_of_tower (Submonoid.powers z) L.subtype⟩

variable (hpur : (Algebra.lsmul R R ↥L (X : R[X])).IsPure)

include hpur

/-- A pure coordinate action lets projectivity descend from the punctured line. -/
theorem projective_iff_projective_localization_X :
    Projective R[X] L ↔ Projective B M := by
  have hi := (IsLocalizedModule.isPure_away_iff z L.subtype).mpr hpur
  have : IsLocalization (⊥ : Submonoid R[X]) R[X] := IsLocalization.self bot_le
  exact projective_iff_of_geometricFiber_injective ⊥ B (Submonoid.powers z) L.subtype
    (fun K _ _ _ ↦ hi.lTensor_injective K)

variable [Algebra R B] [IsScalarTower R R[X] B] [IsScalarTower R B M]

/-- Geometric torsion is detected by coordinate eigenvectors on the
punctured line. Its absence is equivalent to projectivity of the lattice. -/
theorem projective_iff_no_geometricFiber_eigenvectors_of_isPure_X :
    Projective R[X] ↥L ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∀ (t : K) (x : K ⊗[R] M),
        (Algebra.lsmul R R M (algebraMap R[X] B X)).baseChange K x = t • x → x = 0 := by
  obtain ⟨hfp, hflat⟩ := L.finitePresentation_and_flat_localization_X B
  rw [L.projective_iff_projective_localization_X B hpur,
    projective_localization_polynomial_iff (Submonoid.powers z), and_iff_right hflat]

/-- If the punctured module carries a fibrewise injective twisted shift,
both models are finite projective. The shift need not preserve the lattice. -/
theorem finite_projective_of_isPure_X_of_twisted_commute {q : R} {T : Module.End R M}
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1))
    (ht : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (T.baseChange K))
    (h : ∀ x, T (z • x) = q • z • T x) :
    (Module.Finite R[X] ↥L ∧ Projective R[X] ↥L) ∧ (Module.Finite B M ∧ Projective B M) := by
  obtain ⟨hfp, hflat⟩ := L.finitePresentation_and_flat_localization_X B
  have he := L.projective_iff_projective_localization_X B hpur
  have hu := IsLocalization.Away.algebraMap_isUnit (S := B) z
  have hm := (projective_iff_flat_of_twisted_commute hq ht (Submonoid.powers z) hu
    (fun x ↦ by rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, h])).mpr hflat
  exact ⟨⟨inferInstance, he.mpr hm⟩, inferInstance, hm⟩

end Submodule

open Submodule

namespace QPainleve

universe u

variable {R : Type u} {M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (F i))
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}
local notation "haPos" => (fun i (_ : 0 < b i) ↦ ha i)
local notation "hsPos" => (fun i (_ : 0 < b i) ↦ hs i)

variable [Finite ι] (hb : ∀ i, b i ≠ 0) {d : ι → ℤ}
    (hD : Function.Surjective (filtrationDiagonal F d))
    [Module.Finite R (intersectionStep F d)] [Projective R (intersectionStep F d)]
    (hf : ∀ i, 0 < b i → ∀ j < d i, Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, 0 < b i → ∀ j < d i, Projective R ((F i j).Subquotient (F i (j + 1))))
    (hx : ∀ i, ⨆ n, F i n = ⊤)
    (B : Type*) [CommRing B] [Algebra R[X] B] [IsLocalization.Away (X : R[X]) B]
    [Module B M] [IsScalarTower R[X] B M] (a : {i // 0 < b i} → ℤ)

local notation "E" => (⨅ i : Pos, positiveStep haPos hsPos i (a i))

include hb hD hf hp hx

include B in
private theorem punctured_properties :
    FinitePresentation R[X] ↥E ∧ Flat R ↥E ∧ (Algebra.lsmul R R ↥E z).IsPure ∧
      IsLocalizedModule (Submonoid.powers z) (E).subtype := by
  have hz : Function.Bijective fun x : M ↦ z • x :=
    TauCeti.bijective_smul_of_localizationAwayModule B
  have hloc := isLocalizedModule_iInf_positiveStep haPos hsPos hz (fun i ↦ hx i) a
  obtain ⟨hfp, hflat, hpur⟩ :=
    finitePresentation_and_flat_iInf_positiveStep_of_diagonal ha hs hz hb hD hf hp
      (fun i _ ↦ hx i) a
  exact ⟨hfp, hflat, hpur, hloc⟩

include ha hs in
/-- On the punctured line the original module is finitely presented over
any realization of the Laurent polynomial algebra and flat over the base. -/
theorem finitePresentation_and_flat_of_diagonal :
    FinitePresentation B M ∧ Flat R M := by
  obtain ⟨hfp, hflat, _, hloc⟩ := punctured_properties ha hs hb hD hf hp hx B 0
  exact (⨅ i : Pos, positiveStep haPos hsPos i 0).finitePresentation_and_flat_localization_X B

/-- The positive lattice at any cut is projective exactly when its
localization on the punctured line is projective. -/
theorem projective_iInf_positiveStep_iff_projective_localization_of_diagonal :
    Projective R[X] ↥E ↔ Projective B M := by
  obtain ⟨hfp, hflat, hpur, hloc⟩ := punctured_properties ha hs hb hD hf hp hx B a
  exact (E).projective_iff_projective_localization_X B hpur

variable [Algebra R B] [IsScalarTower R R[X] B] [IsScalarTower R B M]

/-- Geometric torsion is detected by coordinate eigenvectors on the
punctured line. Its absence is equivalent to projectivity of the lattice. -/
theorem projective_iInf_positiveStep_iff_no_geometricFiber_eigenvectors_of_diagonal :
    Projective R[X] ↥E ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∀ (t : K) (x : K ⊗[R] M),
        (Algebra.lsmul R R M (algebraMap R[X] B X)).baseChange K x = t • x → x = 0 := by
  obtain ⟨hfp, hflat, hpur, hloc⟩ := punctured_properties ha hs hb hD hf hp hx B a
  exact (E).projective_iff_no_geometricFiber_eigenvectors_of_isPure_X B hpur

/-- If the punctured module carries a fibrewise injective twisted shift,
both models are finite projective. The shift need not preserve the
positive lattice or carry any specified bounds at the opposite rows. -/
theorem finite_projective_of_diagonal_of_twisted_commute {q : R} {T : Module.End R M}
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1))
    (ht : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (T.baseChange K))
    (h : ∀ x, T (z • x) = q • z • T x) :
    (Module.Finite R[X] ↥E ∧ Projective R[X] ↥E) ∧ (Module.Finite B M ∧ Projective B M) := by
  obtain ⟨hfp, hflat, hpur, hloc⟩ := punctured_properties ha hs hb hD hf hp hx B a
  exact (E).finite_projective_of_isPure_X_of_twisted_commute B hpur hq ht h

end QPainleve
