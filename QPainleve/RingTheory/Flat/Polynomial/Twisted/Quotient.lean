/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Twisted.Away
public import TauCeti.RingTheory.Pure.Basic
import TauCeti.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma

/-! # Invariant quotients over the punctured line -/

public section

open Polynomial Module

universe u

namespace Submodule

variable {R : Type u} {B M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
    (S : Submonoid R[X]) [IsLocalization S B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    {q : R} {F : Module.End R M}

local notation "z" => (algebraMap R[X] B X)

include S in
/-- An invariant quotient of a finitely presented base-flat module on
a localized punctured line is projective exactly when the submodule is
finitely generated over the line and pure over the coefficient ring.
The shift need only be injective on geometric fibres and carry the
submodule onto itself. -/
theorem projective_quotient_iff_of_twisted_commute [Flat R M] [FinitePresentation B M]
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1))
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (F.baseChange K))
    (hu : IsUnit z)
    (h : ∀ x, F (z • x) = q • z • F x)
    {P : Submodule B M} (hp : (P.restrictScalars R).map F = P.restrictScalars R) :
    Projective B (M ⧸ P) ↔ P.FG ∧ (P.restrictScalars R).subtype.IsPure := by
  let e := Quotient.restrictScalarsEquiv R P
  let Q := P.restrictScalars R
  have hi : ∀ x ∈ Q, F x ∈ Q := map_le_iff_le_comap.mp hp.le
  let G : Module.End R (M ⧸ P) := Q.mapQ Q F hi
  have hg (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] :
      Function.Injective (G.baseChange K) := by
    change Function.Injective ((Q.mapQ Q F hi).lTensor K)
    have hex := lTensor_exact K (LinearMap.exact_subtype_mkQ Q) Q.mkQ_surjective
    refine LinearMap.injective_of_surjective_of_injective_of_right_exact _ _ _ _
      ((F.restrict hi).lTensor K) (F.lTensor K) _ ?_ ?_ hex hex
      (LinearMap.lTensor_surjective K ((LinearMap.surjective_restrict_iff hi).mpr hp))
      (hf K) (LinearMap.lTensor_surjective K Q.mkQ_surjective)
    · rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, LinearMap.subtype_comp_restrict]
      rfl
    · rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, mapQ_mkQ]
  have he (x : M) : G (P.mkQ x) = P.mkQ (F x) := rfl
  have ht (x : M ⧸ P) : G (z • x) = q • z • G x := by
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    rw [← map_smul P.mkQ, he, h, he]
    rfl
  have hfg : P.FG ↔ FinitePresentation B (M ⧸ P) := by
    rw [← FinitePresentation.fg_ker_iff P.mkQ P.mkQ_surjective, ker_mkQ]
  rw [hfg, isPure_subtype_iff_flat, Flat.equiv_iff e]
  have hiff [FinitePresentation B (M ⧸ P)] : Projective B (M ⧸ P) ↔ Flat R (M ⧸ P) :=
    projective_iff_flat_of_twisted_commute hq hg S hu ht
  constructor
  · intro hm
    have := finitePresentation_of_projective B (M ⧸ P)
    exact ⟨this, hiff.mp hm⟩
  · rintro ⟨_, hm⟩
    exact hiff.mpr hm

end Submodule
