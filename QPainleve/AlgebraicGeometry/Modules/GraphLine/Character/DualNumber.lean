/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Character.Polynomial
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Isomorphisms
public import Mathlib.RingTheory.DualNumber

/-! # Infinitesimally separated graph lines -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Polynomial Scheme.IdealSheafData

variable {R : Type u} [CommRing R]

open scoped DualNumber

local notation "D" => DualNumber R
local notation "π" => Spec.algebraMap D (Polynomial D)

/-- The graphs of two coordinates differing by ε have the same closed
support but distinct annihilators. Their coincidence locus is exactly
the closed subscheme ε = 0. Over each affine test scheme the two
sheaves become isomorphic exactly when ε maps to zero. -/
theorem exists_graphLine_same_support_ne_ideal_add_eps [Nontrivial R]
    (a : R[ε]) (L : InvertibleSheaf (Spec (.of R[ε]))) :
    ∃ M N : (π).graphLineProperty.FullSubcategory,
      (π).graphLineCharacter M X = a ∧ (π).graphLineCharacter N X = a + ε ∧
      Nonempty ((pushforward (π)).obj M.obj.of ≅ L.obj) ∧
      Nonempty ((pushforward (π)).obj N.obj.of ≅ L.obj) ∧
      ((π).graphLineIdeal M).support = ((π).graphLineIdeal N).support ∧
      (π).graphLineIdeal M ≠ (π).graphLineIdeal N ∧
      (π).graphCoincidenceIdeal M N = ofIdealSpec (R := .of D) (Ideal.span {(ε : D)}) ∧
      ∀ {T : Type u} [CommRing T] (g : D →+* T) {Y : Scheme.{u}}
        {p : Y ⟶ Spec (.of (Polynomial D))} {q : Y ⟶ Spec (.of T)},
        IsPullback p q (π) (Spec.map (CommRingCat.ofHom g)) →
          (Nonempty ((pullback p).obj M.obj.of ≅ (pullback p).obj N.obj.of) ↔ g ε = 0) := by
  obtain ⟨M, hM, i⟩ := exists_graphLineCharacter_X_eq a L
  obtain ⟨N, hN, j⟩ := exists_graphLineCharacter_X_eq (a + ε) L
  refine ⟨M, N, hM, hN, i, j, ?_, ?_, ?_, ?_⟩
  · rw [support_graphLineIdeal_eq_iff_isNilpotent_sub_X, hM, hN, add_sub_cancel_left]
    exact DualNumber.isNilpotent_eps
  · rw [Ne, graphLineIdeal_eq_iff_X_eq, hM, hN]
    intro h
    have he : (ε : R[ε]) = 0 := add_left_cancel (h.symm.trans (add_zero a).symm)
    exact one_ne_zero (show (1 : R) = 0 from congrArg TrivSqZeroExt.snd he)
  · rw [graphCoincidenceIdeal_eq_ofIdealSpec_span_sub, hM, hN, add_sub_cancel_left]
  · intro T _ g Y p q H
    rw [H.nonempty_iso_pullback_iff_of_graphLineProperty M N,
      graphCoincidenceIdeal_le_ker_specMap_iff_map_X_eq, hM, hN, map_add]
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    rw [and_iff_left ⟨(pullback _).mapIso (i ≪≫ j.symm)⟩, eq_comm, add_eq_left]

end AlgebraicGeometry.Scheme.Hom
