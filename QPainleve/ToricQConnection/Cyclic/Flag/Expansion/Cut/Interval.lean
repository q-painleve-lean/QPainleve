/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Rows
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Interval
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat

/-! # The ranks of the rows of a split punctured expansion -/

public section

open scoped PowerSeries LaurentSeries
open TauCeti Submodule Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
  QPainleve.LaurentSeries.isScalarTower_of_powerSeries

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules}
    {ι : Fin 2 → Type*} {A : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (π : ∀ i, torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    (s : ∀ i j, Fin (r i j + 1))

local notation "I" => Sigma ι
local notation "P" => cutRow R D π s

/-- The coefficient rank of any full grade of a cut row is the sum
of the ordered multiplicities, even at an intermediate flag position. -/
theorem finite_projective_rankAtStalk_cutRow_grade (b : I) (k : ℤ) :
    let V := (P b k).Subquotient (P b (k + 1))
    Module.Finite R V ∧ Projective R V ∧
      ∀ x : PrimeSpectrum R, rankAtStalk V x = ∑ l, d b.1 b.2 l := by
  let g := (LinearMap.proj b.2).comp (π b.1).toLinearMap
  have hs : Function.Surjective g :=
    (LinearMap.proj_surjective (R := R⸨X⸩) (φ := A b.1) b.2).comp (π b.1).surjective
  have H := (D b.1 b.2).finite_projective_rankAtStalk_expansionStep_subquotient
    (unitX_smul_range_torusExpansionComponents R b.1 g)
    ((span_range_torusExpansionComponents R b.1 g).trans (LinearMap.range_eq_top.mpr hs))
    k 1 (s b.1 b.2) (s b.1 b.2)
  simp only [cyclicJetRank_self, one_mul] at H
  dsimp only
  rw [cutRow_eq_expansionStep, cutRow_eq_expansionStep]
  exact H

/-- Finite jets are projective, so the principal parts at each ordered
position are flat. This is independent of the number of factors. -/
theorem flat_quotient_cutRow (b : I) (k : ℤ) :
    Module.Flat R (Γ(M, U(R)) ⧸ P b k) := by
  refine flat_quotient_of_flat_grades (cutRow_antitone R D π s b)
    (iSup_cutRow R D π s b) fun n _ ↦ ?_
  have := (finite_projective_rankAtStalk_cutRow_grade R D π s b n).2.1
  infer_instance

end QPainleve.ToricQConnection.CyclicEndFlag
