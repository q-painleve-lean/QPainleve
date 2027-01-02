/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Vanishing
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Interval
import QPainleve.Algebra.Module.Filtration.Diagonal.Rank

/-!
# The relative index of a cyclic cut

The rank of a surjective diagonal's kernel plus the weighted cut is
constant as the bounds vary. Comparison at high twists gives both
coefficients of the Hilbert polynomial. In particular the period sum
at either end is forced by the bundle, with no numerical balance
assumption on the specified ranks.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open Module Filter TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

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

variable (k : (Σ i, ι i) → ℤ)
    [∀ i, Fintype (ι i)] [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

local notation "C(" l ")" => cutPolynomialLattices R D π (fun i j ↦ l (Sigma.mk i j)) s
local notation "E(" l ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle C(l))

local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "period(" e ")" => fun b : I ↦
  ite (Sigma.fst b = e) (Int.ofNat (m (Sigma.fst b) (Sigma.snd b))) (0 : ℤ)
local notation "shift(" e "," n ")" => fun b : I ↦ k b - n * period(e) b

local notation "w" => fun b : I ↦ Finset.sum Finset.univ (d (Sigma.fst b) (Sigma.snd b))

private theorem rank_add_sum_eq {c l : I → ℤ}
    (hc : Function.Surjective (filtrationDiagonal P c))
    (hl : Function.Surjective (filtrationDiagonal P l)) (x : PrimeSpectrum R) :
    (rankAtStalk (intersectionStep P c) x : ℤ) + ∑ b, c b * w b =
      (rankAtStalk (intersectionStep P l) x : ℤ) + ∑ b, l b * w b := by
  obtain ⟨_, _⟩ := finite_projective_cutIntersection R D π s c hc
  obtain ⟨_, _⟩ := finite_projective_cutIntersection R D π s l hl
  refine rankAtStalk_intersectionStep_add_sum_eq hc hl x fun b j _ ↦ ?_
  obtain ⟨hf, hp, hr⟩ := finite_projective_rankAtStalk_cutRow_grade R D π s b j
  exact ⟨cutRow_antitone R D π s b (by omega), hf, inferInstance, hr x⟩

private theorem eq_of_eventually_affine {a b c : ℤ}
    (h : ∀ᶠ n : ℤ in atTop, a + b * n = c) : a = c ∧ b = 0 := by
  obtain ⟨n, hn, hn'⟩ :=
    (h.and ((tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually h)).exists
  simp only [id_eq, mul_add, mul_one] at hn'
  have hb : b = 0 := by omega
  exact ⟨by simpa [hb] using hn, hb⟩

variable (V : FiniteLocallyFreeSheaf (projectiveLine R))

/-- The corrected kernel rank at every surjective cut recovers the
degree on each fibre. The slope of the same calculation recovers the
rank from the periods and multiplicities at either end. -/
private theorem rankAtStalk_cutIntersection_and_fiberRank (g : E(k) ⊗ 𝒪(1) ≅ V.obj)
    (c : I → ℤ) (hc : Function.Surjective (filtrationDiagonal P c))
    (x : PrimeSpectrum R) :
    (rankAtStalk (intersectionStep P c) x : ℤ) =
      fiberDegree V x - ∑ b, (c b - k b) * w b ∧
    ∀ e, fiberRank V x = ∑ j, m e j * ∑ l, d e j l := by
  have H (e : Fin 2) :
      fiberDegree V x + ∑ b, k b * w b =
        (rankAtStalk (intersectionStep P c) x : ℤ) + ∑ b, c b * w b ∧
      (fiberRank V x : ℤ) - ∑ b, period(e) b * w b = 0 := by
    apply eq_of_eventually_affine
    filter_upwards [eventually_surjective_filtrationDiagonal_cutRow R D π s k e,
      eventually_rankAtStalk_cutIntersection R D π s k V g e] with n hn hr
    rw [← rank_add_sum_eq R D π s hn hc x, hr x]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  constructor
  · simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sub_sub_eq_add_sub, (H 0).1, add_sub_cancel_right]
  · intro e
    have he := sub_eq_zero.mp (H e).2
    rw [Fintype.sum_sigma] at he
    apply Nat.cast_injective (R := ℤ)
    simpa [Finset.sum_ite_irrel, ite_mul] using he

/-- The rank at every surjective cut, measured from any reference cut
whose twist by one is the given bundle. -/
theorem rankAtStalk_cutIntersection_eq (g : E(k) ⊗ 𝒪(1) ≅ V.obj)
    (c : I → ℤ) (hc : Function.Surjective (filtrationDiagonal P c))
    (x : PrimeSpectrum R) :
    (rankAtStalk (intersectionStep P c) x : ℤ) =
      fiberDegree V x - ∑ b, (c b - k b) * w b :=
  (rankAtStalk_cutIntersection_and_fiberRank R D π s k V g c hc x).1

/-- Each end separately recovers the rank of the given bundle from
its periods and ordered multiplicities. -/
theorem fiberRank_eq_sum_period_mul (g : E(k) ⊗ 𝒪(1) ≅ V.obj)
    (x : PrimeSpectrum R) (e : Fin 2) :
    fiberRank V x = ∑ j, m e j * ∑ l, d e j l := by
  obtain ⟨n, hn⟩ :=
    (eventually_surjective_filtrationDiagonal_cutRow_sub R D π s k).exists
  exact (rankAtStalk_cutIntersection_and_fiberRank R D π s k V g _ hn x).2 e

end QPainleve.ToricQConnection.CyclicEndFlag
