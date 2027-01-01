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
open LaurentPolynomial
open CategoryTheory CategoryTheory.Limits MonoidalCategory Function Module Submodule
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

section

variable {ι : Type*} {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (hs : ∀ i n, (T 1 : R[T;T⁻¹]) • P i n = P i (n + b i))
    {L : (ι → ℤ) → PolynomialLattices R M} (hL : IsDiagonal L P b)
    (hb : ∀ i, b i ≠ 0) (c : ι → ℤ)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle (L c))
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "c(" t ")" => twistCut b c 0 t

include hs hL hb in
theorem IsDiagonal.finrank_cohomologyZero_twist (t : ℤ) :
    finrank R (Cohomology (E ⊗ 𝒪(t)) 0) = finrank R (intersectionStep P c(t)) := by
  have e := IsDiagonal.cohomologyZeroTwistEquiv hs hL c 0 t hb
  rw [zero_add] at e
  exact e.finrank_eq

include hs hL hb in
theorem IsDiagonal.card_degree_of_split [Nontrivial R] {J : Type*} [Fintype J]
    (w : J → ℤ) (n : ℤ) :
    (E ≅ ⨁ fun j ↦ 𝒪(w j)) → Fintype.card {j // w j = n} =
      finrank R (intersectionStep P c(-n)) + finrank R (intersectionStep P c(-n - 2)) -
        2 * finrank R (intersectionStep P c(-n - 1)) := by
  intro e
  rw [card_degree_eq_of_split w e]
  simp only [IsDiagonal.finrank_cohomologyZero_twist hs hL hb c]

end

variable {ι : Type*} {R M : Type u} [Field R] [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (hs : ∀ i n, (T 1 : R[T;T⁻¹]) • P i n = P i (n + b i))
    {L : (ι → ℤ) → PolynomialLattices R M} (hL : IsDiagonal L P b)
    (hb : ∀ i, b i ≠ 0) (c : ι → ℤ)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle (L c))
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "c(" t ")" => twistCut b c 0 t

include hs hL hb in
theorem IsDiagonal.nonempty_iso_iff_finrank_intersectionStep
    (V : FiniteLocallyFreeSheaf (projectiveLine R)) :
    Nonempty (E ≅ V.obj) ↔ ∀ t : ℤ,
      finrank R (intersectionStep P c(t)) = finrank R (Cohomology (V.obj ⊗ 𝒪(t)) 0) := by
  rw [nonempty_iso_iff_finrank_twists_eq]
  simp only [IsDiagonal.finrank_cohomologyZero_twist hs hL hb c]

local notation "V" => bundle (L c(1))
local notation "Fr" => FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine R)
local notation "A" => fun i ↦ P i (c i)
local notation "pos" => fun i ↦ 0 < b i
local notation "h₀" => IsDiagonal.forall_mem_iff_mem_chart_zero hL c
local notation "h₁" => IsDiagonal.forall_mem_iff_mem_chart_one hL hb c

variable (su : Surjective (LinearMap.pi fun i : {i // 0 < b i} ↦ (P i (c i)).mkQ))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬0 < b i} ↦ (P i (c i)).mkQ))

include hs hL hb su sv

/-- After twisting at infinity the bundle is trivial exactly when the diagonal
at the original cut is bijective. -/
theorem IsDiagonal.nonempty_iso_infinity_free_iff {n : ℕ}
    (hn : FiniteLocallyFreeSheaf.isConstantRank (projectiveLine R) n V) :
    Nonempty ((V).obj ≅ (Fr n).obj.obj) ↔ Bijective (filtrationDiagonal P c) := by
  obtain ⟨e⟩ := IsDiagonal.nonempty_iso_infinityTwistDown hs hL c
  rw [filtrationDiagonal_def]
  apply nonempty_iso_free_iff_bijective (k := R) (n := n) ⟨V, hn⟩
  · exact ((cohomologyBaseLinearEquivOfIso R e 0).trans
      ((L c).cohomologyZeroEquivKer A pos h₀ h₁)).toEquiv
  · exact ((cohomologyBaseLinearEquivOfIso R e 1).trans
      ((L c).cokernelEquivCohomologyOne A pos h₀ h₁ su sv).symm).toEquiv

/-- The twist at infinity splits as a line of degree one and a trivial
bundle exactly when the diagonal is onto with one-dimensional kernel. -/
theorem IsDiagonal.nonempty_iso_infinity_one_biprod_free_iff {n : ℕ}
    (hn : FiniteLocallyFreeSheaf.isConstantRank (projectiveLine R) (n + 1) V) :
    Nonempty ((V).obj ≅ 𝒪(1) ⊞ (Fr n).obj.obj) ↔
      finrank R (intersectionStep P c) = 1 ∧ Surjective (filtrationDiagonal P c) := by
  obtain ⟨e⟩ := IsDiagonal.nonempty_iso_infinityTwistDown hs hL c
  refine (nonempty_iso_one_biprod_free_iff (k := R) (n := n) ⟨V, hn⟩).trans ?_
  have := finite_cohomology_of_isProper R E 1
  rw [(cohomologyBaseLinearEquivOfIso R e 0).finrank_eq,
    ((L c).cohomologyZeroEquivKer A pos h₀ h₁).finrank_eq,
    (cohomologyBaseLinearEquivOfIso R e 1).finrank_eq, finrank_zero_iff,
    ← ker_filtrationDiagonal P c, filtrationDiagonal_def,
    (L c).surjective_iff_subsingleton_cohomologyOne A pos h₀ h₁ su sv]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
