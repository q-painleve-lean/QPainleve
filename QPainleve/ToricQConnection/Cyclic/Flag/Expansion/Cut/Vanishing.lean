/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Obstruction
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Hilbert
import QPainleve.Order.Int
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Twist

/-!
# Uniform approximation along a chosen end

Relaxing one end by a multiple of each local period amounts to
twisting the glued bundle at that point. Consequently a single bound
works over the whole affine base and for every weaker simultaneous cut.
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
    [∀ i, Finite (ι i)] [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

local notation "C(" l ")" => cutPolynomialLattices R D π (fun i j ↦ l (Sigma.mk i j)) s
local notation "E(" l ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle C(l))

local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "period(" e ")" => fun b : I ↦
  ite (Sigma.fst b = e) (Int.ofNat (m (Sigma.fst b) (Sigma.snd b))) (0 : ℤ)
local notation "shift(" e "," n ")" => fun b : I ↦ k b - n * period(e) b

private theorem nonempty_iso_shift (e : Fin 2) (n : ℤ) :
    Nonempty (E(k) ⊗ 𝒪(n) ≅ E(shift(e,n))) := by
  let b := if e = 0 then n else 0
  let c := if e = 0 then 0 else n
  have he : n = b + c := by unfold b c; split <;> simp
  refine ⟨eqToIso (congrArg (fun z ↦ E(k) ⊗ 𝒪(z)) he) ≪≫
    cutTwistIso R D π _ s b c _ ?_⟩
  intro i j
  fin_cases i <;> fin_cases e <;> simp [b, c] <;> ring

/-- After sufficiently many periods at either chosen end all prescribed
principal parts are realized. No hypothesis on the slope or shift operator
on the common torus is required. -/
theorem eventually_surjective_filtrationDiagonal_cutRow (e : Fin 2) :
    ∀ᶠ n : ℤ in atTop, Function.Surjective (filtrationDiagonal P shift(e,n)) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R (C(k)).bundle]
    with n hn
  obtain ⟨g⟩ := nonempty_iso_shift R D π s k e n
  have := hn.2.2.1
  exact (surjective_filtrationDiagonal_cutRow_iff R D π s _).mpr
    (cohomologyBaseLinearEquivOfIso R g 1).surjective.subsingleton

/-- A fixed sufficiently low constant bound suffices for every flag
position and all weaker cuts. At each such cut the kernel is finite
projective, including over a nonreduced base. -/
theorem exists_surjective_finite_projective_cutRow :
    ∃ n : ℕ, ∀ l : I → ℤ, (∀ b, l b ≤ -(n : ℤ)) → ∀ v : ∀ i j, Fin (r i j + 1),
      Function.Surjective (filtrationDiagonal (cutRow R D π v) l) ∧
        Module.Finite R (intersectionStep (cutRow R D π v) l) ∧
        Projective R (intersectionStep (cutRow R D π v) l) := by
  let w : ∀ i j, Fin (r i j + 1) := fun _ _ ↦ 0
  obtain ⟨z, hz⟩ := (eventually_surjective_filtrationDiagonal_cutRow R D π w 0 0).exists
  let c : I → ℤ := fun b ↦ (0 : I → ℤ) b - z * period(0) b
  obtain ⟨n, hn⟩ := Int.exists_uniform_lower c
  refine ⟨n, ?_⟩
  intro l hl v
  suffices hs : Function.Surjective (filtrationDiagonal (cutRow R D π v) l) from
    ⟨hs, finite_projective_cutIntersection R D π v l hs⟩
  rw [filtrationDiagonal_def] at hz ⊢
  refine Subquotient.surjective_pi_mkQ_of_le _ _ ?_ hz
  intro b
  have he : l b ≤ c b := (hl b).trans (hn b)
  refine (cutRow_antitone R D π w b he).trans ?_
  intro x hx
  rw [mem_cutRow] at hx ⊢
  exact (D b.1 b.2).lattice_right_monotone _ (Fin.zero_le _) hx

/-- Every sufficiently deep uniform translation of any reference cut
has surjective diagonal. -/
theorem eventually_surjective_filtrationDiagonal_cutRow_sub :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (filtrationDiagonal P (fun b ↦ k b - n)) := by
  obtain ⟨z, hz⟩ := exists_surjective_finite_projective_cutRow R D π
  obtain ⟨n, hn⟩ := Int.exists_forall_sub_mul_le (l := k) (c := fun _ ↦ -(z : ℤ))
    (b := fun _ ↦ 1) (by simp)
  filter_upwards [eventually_ge_atTop n] with l hl
  exact (hz _ (fun b ↦ by simpa only [Nat.cast_one, mul_one] using hn l hl b) s).1

variable (V : FiniteLocallyFreeSheaf (projectiveLine R))

private theorem eventually_rankAtStalk_twist {B : (projectiveLine R).Modules}
    (g : B ⊗ 𝒪(1) ≅ V.obj) :
    ∀ᶠ n : ℤ in atTop, ∀ x : PrimeSpectrum R,
      (rankAtStalk (R := R) (Cohomology (B ⊗ 𝒪(n)) 0) x : ℤ) =
        fiberDegree V x + fiberRank V x * n := by
  have ht : Tendsto (fun n : ℤ ↦ n - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  filter_upwards [ht.eventually (eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add V)]
    with n hn
  let h : V.obj ⊗ 𝒪(n - 1) ≅ B ⊗ 𝒪(n) :=
    whiskerRightIso g.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (Proj.twistingSheaf.tensorObjIso (coord R) (coord_mem R)
        (iSup_basicOpen_coord_eq_top R) 1 (n - 1)) ≪≫
      eqToIso (congrArg (fun z ↦ B ⊗ 𝒪(z)) (show 1 + (n - 1) = n by omega))
  intro x
  rw [← rankAtStalk_eq_of_equiv (cohomologyBaseLinearEquivOfIso R h 0)]
  simpa only [sub_add_cancel] using hn x

/-- If the bundle at the reference cut is the negative twist of `V`,
moving that cut down by `n` periods at one end gives the Hilbert
polynomial of `V` at `n - 1`. The bound works simultaneously at all
primes, with no constancy assumption on the fibre invariants. -/
theorem eventually_rankAtStalk_cutIntersection (g : E(k) ⊗ 𝒪(1) ≅ V.obj) (e : Fin 2) :
    ∀ᶠ n : ℤ in atTop, ∀ x : PrimeSpectrum R,
      (rankAtStalk (intersectionStep P shift(e,n)) x : ℤ) =
        fiberDegree V x + fiberRank V x * n := by
  filter_upwards [eventually_rankAtStalk_twist R V g] with n hn
  obtain ⟨f⟩ := nonempty_iso_shift R D π s k e n
  let u := (cohomologyBaseLinearEquivOfIso R f 0).trans
    (cohomologyZeroEquivCutIntersection R D π s shift(e,n))
  intro x
  rw [← rankAtStalk_eq_of_equiv u]
  exact hn x

end QPainleve.ToricQConnection.CyclicEndFlag
