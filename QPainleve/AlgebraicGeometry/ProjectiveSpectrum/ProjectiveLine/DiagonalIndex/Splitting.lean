/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Cuts
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Splitting.Detection

/-! # Detecting the splitting of diagonal bundles by intersections -/

public noncomputable section

open scoped Pointwise
open LaurentPolynomial QPainleve QPainleve.IntegralTorus
open CategoryTheory CategoryTheory.Limits MonoidalCategory Function Module Submodule
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

section

variable {ι : Type*} {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    {X : (Module.End R M)ˣ} (hs : ∀ i n, X • P i n = P i (n + b i))
    {L : letI := Module.compHom M (laurentEval (R := R) X).toRingHom;
      (ι → ℤ) → PolynomialLattices R M}
    (hL : letI := Module.compHom M (laurentEval (R := R) X).toRingHom; IsDiagonal L P b)
    (hb : ∀ i, b i ≠ 0) (c : ι → ℤ)

local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "E" => ObjectProperty.FullSubcategory.obj (bundle (L c))
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "c(" t ")" => transverseTwistCut b c 0 t

include hs hL hb in
theorem IsDiagonal.finrank_cohomologyZero_twist (t : ℤ) :
    letI := act
    finrank R (Cohomology (E ⊗ 𝒪(t)) 0) = finrank R (intersectionStep P c(t)) := by
  let := act
  have e := IsDiagonal.cohomologyZeroTwistEquiv hs hL c 0 t hb
  rw [zero_add] at e
  exact e.finrank_eq

include hs hL hb in
theorem IsDiagonal.card_degree_of_split [Nontrivial R] {J : Type*} [Fintype J]
    (w : J → ℤ) (n : ℤ) :
    letI := act
    (E ≅ ⨁ fun j ↦ 𝒪(w j)) → Fintype.card {j // w j = n} =
      finrank R (intersectionStep P c(-n)) + finrank R (intersectionStep P c(-n - 2)) -
        2 * finrank R (intersectionStep P c(-n - 1)) := by
  let := act
  intro e
  rw [card_degree_eq_of_split w e]
  simp only [IsDiagonal.finrank_cohomologyZero_twist hs hL hb c]

end

variable {ι : Type*} {R M : Type u} [Field R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    {X : (Module.End R M)ˣ} (hs : ∀ i n, X • P i n = P i (n + b i))
    {L : letI := Module.compHom M (laurentEval (R := R) X).toRingHom;
      (ι → ℤ) → PolynomialLattices R M}
    (hL : letI := Module.compHom M (laurentEval (R := R) X).toRingHom; IsDiagonal L P b)
    (hb : ∀ i, b i ≠ 0) (c : ι → ℤ)

local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "E" => ObjectProperty.FullSubcategory.obj (bundle (L c))
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "c(" t ")" => transverseTwistCut b c 0 t

include hs hL hb in
theorem IsDiagonal.nonempty_iso_iff_finrank_intersectionStep
    (V : FiniteLocallyFreeSheaf (projectiveLine R)) :
    letI := act
    Nonempty (E ≅ V.obj) ↔ ∀ t : ℤ,
      finrank R (intersectionStep P c(t)) = finrank R (Cohomology (V.obj ⊗ 𝒪(t)) 0) := by
  let := act
  rw [nonempty_iso_iff_finrank_twists_eq]
  simp only [IsDiagonal.finrank_cohomologyZero_twist hs hL hb c]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
