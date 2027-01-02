/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Fiber
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Rank
import QPainleve.Algebra.BigOperators.Finset.Int
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import TauCeti.RingTheory.Flat.Pi

/-!
# Degree and the relative diagonal condition

With the last flag positions, the bounds zero at the first end and one
period at infinity recover `V(−∞)`. Its twist by one is `V`. This identifies
constant fibre degree with the existence of a single surjective diagonal
of the predicted rank on the affine base.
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

variable (V : FiniteLocallyFreeSheaf (projectiveLine R))
    {ι : Fin 2 → Type*} {A : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (π : ∀ i, torusExpansionModule R V.obj i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    [∀ i, Fintype (ι i)]

local notation "I" => Sigma ι
local notation "w" => fun b : I ↦ Finset.sum Finset.univ (d (Sigma.fst b) (Sigma.snd b))

local instance : Module.Finite Γ(projectiveLine R, U(R)) Γ(V.obj, U(R)) :=
  (V.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp V.property _
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))).1

local instance : Projective Γ(projectiveLine R, U(R)) Γ(V.obj, U(R)) :=
  (V.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp V.property _
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))).2

local instance : V.obj.IsQuasicoherent :=
  have := V.property.2
  inferInstance

section

variable (s : ∀ i j, Fin (r i j + 1)) (k : (Σ i, ι i) → ℤ)

local notation "P" => cutRow R D π s
local notation "lo(" n ")" => fun b : I ↦ k b - (n : ℤ)
local notation "C" => cutPolynomialLattices R D π (fun i j ↦ k (Sigma.mk i j)) s
local notation "E" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle C)
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n

/-- The diagonal at a uniform distance below the reference cut has
kernel rank equal to the fibre degree plus the total admitted width.
Neither this formula nor the resulting rank identity uses stability. -/
theorem rankAtStalk_intersectionStep_cutRow_eq_fiberDegree_add_of_iso
    (g : E ⊗ 𝒪(1) ≅ V.obj) (n : ℕ)
    (hs : Function.Surjective (filtrationDiagonal P lo(n))) (x : PrimeSpectrum R) :
    (rankAtStalk (intersectionStep P lo(n)) x : ℤ) =
      fiberDegree V x + n * (∑ b, w b : ℕ) := by
  have h := rankAtStalk_intersectionStep_cutRow_eq R D π s k V g lo(n) hs x
  have he (b : I) : k b - (n : ℤ) - k b = -(n : ℤ) := by omega
  simpa only [he, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add, Nat.cast_sum, Finset.mul_sum] using h

/-- At any fixed surjective bound this is a test for constant degree,
including negative degrees. -/
theorem hasDiagonalRank_iff_forall_fiberDegree_eq_of_iso
    (g : E ⊗ 𝒪(1) ≅ V.obj) (n u : ℕ)
    (hs : Function.Surjective (filtrationDiagonal P lo(n))) :
    HasDiagonalRank (fun b ↦ P b (lo(n) b)) u ↔
      ∀ x, fiberDegree V x = (u : ℤ) - n * (∑ b, w b : ℕ) := by
  obtain ⟨hf, hp⟩ := finite_projective_intersectionStep_cutRow R D π s lo(n) hs
  rw [hasDiagonalRank_iff, ← intersectionStep_def P lo(n), ← filtrationDiagonal_def P lo(n),
    and_iff_right hs, and_iff_right hf, and_iff_right hp]
  refine forall_congr' fun x ↦ ?_
  rw [← Nat.cast_inj (R := ℤ),
    rankAtStalk_intersectionStep_cutRow_eq_fiberDegree_add_of_iso R V D π s k g n hs,
    eq_sub_iff_add_eq]

/-- The relative degree condition is equivalent to the diagonal rank
test from a single uniform cut. Degree one gives the index-one condition.
This also covers the empty spectrum. -/
theorem forall_fiberDegree_eq_iff_exists_hasDiagonalRank_of_iso
    (g : E ⊗ 𝒪(1) ≅ V.obj) (e : ℕ) :
    (∀ x, fiberDegree V x = e) ↔
      ∃ n : ℕ, HasDiagonalRank (fun b ↦ P b (lo(n) b)) (e + n * ∑ b, w b) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ :=
      (eventually_surjective_filtrationDiagonal_cutRow_sub R D π s k).exists
    refine ⟨n, (hasDiagonalRank_iff_forall_fiberDegree_eq_of_iso R V D π s k g n _ hn).mpr ?_⟩
    simpa only [Nat.cast_add, Nat.cast_mul, add_sub_cancel_right] using h
  · rintro ⟨n, hn⟩
    have hs : Function.Surjective (filtrationDiagonal P lo(n)) := by
      rw [filtrationDiagonal_def]
      exact hn.surjective
    simpa only [Nat.cast_add, Nat.cast_mul, add_sub_cancel_right] using
      (hasDiagonalRank_iff_forall_fiberDegree_eq_of_iso R V D π s k g n _ hs).mp hn

attribute [local instance] Submodule.extendedGroup

/-- On every field-valued point the diagonal has finite defects at
every cut. Its signed index is the fibre degree minus the weighted
change from the reference bounds. The index at the reference cut
therefore gives the fibre degree even when the diagonal is not onto. -/
theorem finite_and_index_filtrationDiagonal_cutRow_baseChange_of_iso
    (g : E ⊗ 𝒪(1) ≅ V.obj) (c : I → ℤ)
    (K : Type*) [Field K] [Algebra R K] :
    let x := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let G b j := (P b j).baseChange K
    Module.Finite K (intersectionStep G c) ∧
      Module.Finite K ((∀ b, TensorProduct R K Γ(V.obj, U(R)) ⧸ G b (c b)) ⧸
        LinearMap.range (filtrationDiagonal G c)) ∧
      (filtrationDiagonal G c).index = fiberDegree V x - ∑ b, (c b - k b) * w b := by
  intro x G
  obtain ⟨n, hn⟩ := (eventually_surjective_filtrationDiagonal_cutRow_sub R D π s k).exists
  let l := lo(n)
  obtain ⟨hf, hp⟩ := finite_projective_intersectionStep_cutRow R D π s l hn
  have hgr := finite_projective_rankAtStalk_cutRow_grade R D π s
  have hfl (b : I) (j : ℤ) : Flat R ((P b j).Subquotient (P b (j + 1))) := by
    have := (hgr b j).2.1
    infer_instance
  have ha := cutRow_antitone R D π s
  have hq (b : I) (j : ℤ) : Flat R (Γ(V.obj, U(R)) ⧸ P b j) :=
    flat_quotient_of_flat_grades (ha b) (iSup_cutRow R D π s b) (fun u _ ↦ hfl b u)
  have hmin := Subquotient.surjective_pi_mkQ_of_le (fun b ↦ P b (min (c b) (l b)))
    (fun b ↦ P b (l b)) (fun b ↦ ha b (min_le_right _ _))
    (by rw [← filtrationDiagonal_def P]; exact hn)
  obtain ⟨hk, hc, hi⟩ := finite_and_index_filtrationDiagonal_baseChange_of_injective
    hn hf inferInstance c (fun b ↦ (ha b).antitoneOn _)
    (fun b j _ ↦ (hgr b j).1) (fun b j _ ↦ hfl b j) K
    ((isPure_iInf_of_surjective_pi_mkQ hmin).lTensor_injective K)
    (fun b _ ↦ (isPure_subtype_of_flat_grades (ha b) (iSup_cutRow R D π s b)
      (fun j _ ↦ hfl b j)).lTensor_injective K)
  refine ⟨hk, hc, hi.trans ?_⟩
  have h := rankAtStalk_intersectionStep_cutRow_eq R D π s k V g l hn x
  simp only [sub_mul, Finset.sum_sub_distrib, sub_sub_eq_add_sub] at h ⊢
  have hrow b j y := (hgr b j).2.2 y
  simpa only [hrow] using Finset.interval_index_min (d := w) (c := l) h c

end

local notation "s₀" => fun i j ↦ Fin.last (r i j)
local notation "P" => cutRow R D π s₀
local notation "k₀" => fun b : I ↦
  ite (Sigma.fst b = 0) (0 : ℤ) (Int.ofNat (m (Sigma.fst b) (Sigma.snd b)))
local notation "lo(" n ")" => fun b : I ↦ k₀ b - (n : ℤ)

variable (hL : ∀ i x, x ∈ formalChart R V.obj i ↔ ∀ j, π i x j ∈ L i j)

include hL in
/-- Kernel rank for the last flag positions of a splitting of the formal charts. -/
theorem rankAtStalk_intersectionStep_cutRow_eq_fiberDegree_add (n : ℕ)
    (hs : Function.Surjective (filtrationDiagonal P lo(n))) (x : PrimeSpectrum R) :
    (rankAtStalk (intersectionStep P lo(n)) x : ℤ) =
      fiberDegree V x + n * (∑ b, w b : ℕ) :=
  rankAtStalk_intersectionStep_cutRow_eq_fiberDegree_add_of_iso R V D π s₀ k₀
    (recoveryIso R D π
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R V.property) hL) n hs x

include hL in
/-- The diagonal rank test at a fixed surjective cut of the recovered bundle. -/
theorem hasDiagonalRank_iff_forall_fiberDegree_eq (n u : ℕ)
    (hs : Function.Surjective (filtrationDiagonal P lo(n))) :
    HasDiagonalRank (fun b ↦ P b (lo(n) b)) u ↔
      ∀ x, fiberDegree V x = (u : ℤ) - n * (∑ b, w b : ℕ) :=
  hasDiagonalRank_iff_forall_fiberDegree_eq_of_iso R V D π s₀ k₀
    (recoveryIso R D π
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R V.property) hL) n u hs

include hL in
/-- Constant fibre degree is detected by one uniform cut of the recovered bundle. -/
theorem forall_fiberDegree_eq_iff_exists_hasDiagonalRank (e : ℕ) :
    (∀ x, fiberDegree V x = e) ↔
      ∃ n : ℕ, HasDiagonalRank (fun b ↦ P b (lo(n) b)) (e + n * ∑ b, w b) :=
  forall_fiberDegree_eq_iff_exists_hasDiagonalRank_of_iso R V D π s₀ k₀
    (recoveryIso R D π
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R V.property) hL) e

attribute [local instance] Submodule.extendedGroup

include hL in
/-- The field-valued index formula for the last flag positions of the recovered bundle. -/
theorem finite_and_index_filtrationDiagonal_cutRow_baseChange (c : I → ℤ)
    (K : Type*) [Field K] [Algebra R K] :
    let x := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let G b j := (P b j).baseChange K
    Module.Finite K (intersectionStep G c) ∧
      Module.Finite K ((∀ b, TensorProduct R K Γ(V.obj, U(R)) ⧸ G b (c b)) ⧸
        LinearMap.range (filtrationDiagonal G c)) ∧
      (filtrationDiagonal G c).index = fiberDegree V x - ∑ b, (c b - k₀ b) * w b :=
  finite_and_index_filtrationDiagonal_cutRow_baseChange_of_iso R V D π s₀ k₀
    (recoveryIso R D π
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R V.property) hL) c K

end QPainleve.ToricQConnection.CyclicEndFlag
