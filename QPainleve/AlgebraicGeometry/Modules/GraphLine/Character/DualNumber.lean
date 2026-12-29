/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Character.Polynomial
public import TauCeti.Algebra.DualNumber.Basic

/-! # Infinitesimally separated graph lines -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DualNumber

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
          (Nonempty ((pullback p).obj M.obj.of ≅ (pullback p).obj N.obj.of) ↔ g ε = 0) :=
  Scheme.Hom.exists_graphLine_same_support_ne_ideal_add_of_isNilpotent a
    eps_ne_zero isNilpotent_eps L

end DualNumber
