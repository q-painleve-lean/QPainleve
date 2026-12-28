/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Twisted.Away

/-! # Invariant quotients over the punctured line -/

public section

open Polynomial Module

namespace Submodule

variable {R B M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
    (S : Submonoid R[X]) [IsLocalization S B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    {q : Rˣ} {F : M ≃ₗ[R] M}

local notation "z" => (algebraMap R[X] B X)

include S in
/-- An invariant quotient of a finitely presented base-flat module on
a localized punctured line is projective exactly when the submodule is
finitely generated over the line and pure over the coefficient ring.
Forward and backward shift invariance are encoded by equality of images. -/
theorem projective_quotient_iff_of_twisted_commute [Flat R M] [FinitePresentation B M]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (hu : IsUnit z)
    (h : ∀ x, F (z • x) = (q : R) • z • F x)
    {P : Submodule B M} (hp : (P.restrictScalars R).map F.toLinearMap = P.restrictScalars R) :
    Projective B (M ⧸ P) ↔ P.FG ∧ (P.restrictScalars R).subtype.IsPure := by
  let e := Quotient.restrictScalarsEquiv R P
  let G := e.symm.trans ((Quotient.equiv _ _ F hp).trans e)
  have he (x : M) : G (P.mkQ x) = P.mkQ (F x) := rfl
  have ht (x : M ⧸ P) : G (z • x) = (q : R) • z • G x := by
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    rw [← map_smul P.mkQ, he, h, he]
    rfl
  have hfg : P.FG ↔ FinitePresentation B (M ⧸ P) := by
    rw [← FinitePresentation.fg_ker_iff P.mkQ P.mkQ_surjective, ker_mkQ]
  rw [hfg, isPure_subtype_iff_flat, Flat.equiv_iff e]
  have hiff [FinitePresentation B (M ⧸ P)] : Projective B (M ⧸ P) ↔ Flat R (M ⧸ P) :=
    projective_iff_flat_of_twisted_commute hq (F := G.toLinearMap)
      (fun K _ _ _ ↦ G.isPure.lTensor_injective K) S hu ht
  constructor
  · intro hm
    have := finitePresentation_of_projective B (M ⧸ P)
    exact ⟨this, hiff.mp hm⟩
  · rintro ⟨_, hm⟩
    exact hiff.mpr hm

end Submodule
