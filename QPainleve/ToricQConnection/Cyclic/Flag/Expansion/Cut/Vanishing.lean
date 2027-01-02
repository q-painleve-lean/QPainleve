/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Obstruction
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Hilbert
import QPainleve.Order.Int
import QPainleve.RingTheory.LaurentSeries.ScalarTower
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cohomology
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
theorem exists_surjective_filtrationDiagonal_and_finite_projective_intersectionStep_cutRow :
    ∃ n : ℕ, ∀ l : I → ℤ, (∀ b, l b ≤ -(n : ℤ)) → ∀ v : ∀ i j, Fin (r i j + 1),
      Function.Surjective (filtrationDiagonal (cutRow R D π v) l) ∧
        Module.Finite R (intersectionStep (cutRow R D π v) l) ∧
        Projective R (intersectionStep (cutRow R D π v) l) := by
  let f : ∀ b : I, Γ(M, U(R)) →ₗ[R] A b.1 b.2 := fun b ↦
    torusExpansionComponents R b.1 ((LinearMap.proj b.2).comp (π b.1).toLinearMap)
  have := isScalarTower_sectionsBaseModule R M U(R)
  let u := affineCoordinateUnit R (V := U(R)) inf_le_left inf_le_right
  let T : Γ(M, U(R)) ≃ₗ[R] Γ(M, U(R)) :=
    { toFun := fun x ↦ u • x
      invFun := fun x ↦ u⁻¹ • x
      left_inv := inv_smul_smul u
      right_inv := smul_inv_smul u
      map_add' := smul_add u
      map_smul' := fun r x ↦ by
        change u.val • (r • x) = r • (u.val • x)
        exact smul_algebra_smul_comm r u.val x }
  have hshift (b : I) (x : Γ(M, U(R))) :
      f b (T x) = (TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^
        (if b.1 = 0 then (1 : ℤ) else -1) • f b x := by
    have h := torusExpansion_affineCoordinateUnit_smul R M b.1 (-1) 1 x
    have h1 : (if b.1 = 0 then -(-1 : ℤ) else 1) = 1 := by split <;> norm_num
    have h2 : (if b.1 = 0 then -(-1 : ℤ) else -1) = if b.1 = 0 then 1 else -1 := by
      split <;> norm_num
    rw [h1, zpow_one, h2] at h
    simp only [f, T, u, torusExpansionComponents_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, Units.smul_def, (π b.1).map_smul, Pi.smul_apply, ← Units.smul_def]
  have hspan (i : Fin 2) (q : I → Prop) (hq : ∀ b, q b ↔ b.1 = i) :
      span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun b : Subtype q ↦ A b.val.1 b.val.2)
        (fun b ↦ f b.val))) = ⊤ := by
    let eqv : (∀ j : ι i, A i j) ≃ₗ[R⸨X⸩] (∀ b : Subtype q, A b.val.1 b.val.2) :=
      { toFun := fun g ⟨⟨_, j⟩, hb⟩ ↦ by cases (hq _).mp hb; exact g j
        invFun := fun g j ↦ g ⟨⟨i, j⟩, (hq ⟨i, j⟩).mpr rfl⟩
        map_add' := fun _ _ ↦ by ext ⟨⟨_, _⟩, hb⟩; cases (hq _).mp hb; rfl
        map_smul' := fun _ _ ↦ by ext ⟨⟨_, _⟩, hb⟩; cases (hq _).mp hb; rfl
        left_inv := fun _ ↦ by ext _; rfl
        right_inv := fun _ ↦ by ext ⟨⟨_, _⟩, hb⟩; cases (hq _).mp hb; rfl }
    have hcomp : LinearMap.pi (φ := fun b : Subtype q ↦ A b.val.1 b.val.2) (fun b ↦ f b.val) =
        torusExpansionComponents R i ((π i).trans eqv).toLinearMap := by
      ext x ⟨⟨_, _⟩, hb⟩
      simp only [LinearMap.pi_apply, torusExpansionComponents_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, f, LinearMap.comp_apply, LinearMap.proj_apply]
      cases (hq _).mp hb
      rfl
    rw [hcomp, span_range_torusExpansionComponents, LinearMap.range_eq_top]
    exact ((π i).trans eqv).surjective
  obtain ⟨n, hn⟩ := exists_surjective_filtrationDiagonal_and_finite_projective_intersectionStep
    (fun b : I ↦ D b.1 b.2) (f := f) (fun b : I ↦ b.1 = 0) (T := T)
    (fun b hb x ↦ by simpa [hb] using hshift b x)
    (fun b hb x ↦ by simpa [hb] using hshift b x)
    (hspan 1 (fun b ↦ ¬b.1 = 0) (fun b ↦ ⟨Fin.eq_one_of_ne_zero _, fun h ↦ by simp [h]⟩))
    (by
      rw [hspan 0 (fun b ↦ b.1 = 0) (fun _ ↦ Iff.rfl)]
      simp [Submodule.map_top, LinearMap.range_eq_top.mpr (LinearMap.proj_surjective _),
        Submodule.pi_top])
    (0 : I → ℤ)
  refine ⟨n, fun l hl v ↦ ?_⟩
  have hrow : cutRow R D π v = fun b z ↦ (D b.1 b.2).expansionStep (f b) z (v b.1 b.2) := by
    funext b z
    exact cutRow_eq_expansionStep R D π v b z
  rw [hrow]
  refine hn l (fun b _ ↦ by simpa using hl b)
    (fun b _ ↦ (hl b).trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)))
    (fun b ↦ v b.1 b.2) (cutPolynomialLattices R D π (fun i j ↦ l ⟨i, j⟩) v)
    (fun x hx ↦ (mem_cutPolynomialLattices_chart R D π _ v 0 x).mpr fun j ↦ by
      simpa only [mem_expansionStep, f, torusExpansionComponents_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearEquiv.coe_toLinearMap] using hx ⟨0, j⟩ rfl)
    (fun x hx ↦ (mem_cutPolynomialLattices_chart R D π _ v 1 x).mpr fun j ↦ by
      simpa only [mem_expansionStep, f, torusExpansionComponents_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearEquiv.coe_toLinearMap] using hx ⟨1, j⟩ one_ne_zero)
    (by
      ext x
      simp only [mem_intersectionStep, mem_inf, PolynomialLattices.mem_baseChart,
        mem_cutPolynomialLattices_chart, mem_expansionStep, f, torusExpansionComponents_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
        Sigma.forall, Fin.forall_fin_two])

/-- Every sufficiently deep uniform translation of any reference cut
has surjective diagonal. -/
theorem eventually_surjective_filtrationDiagonal_cutRow_sub :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (filtrationDiagonal P (fun b ↦ k b - n)) := by
  obtain ⟨z, hz⟩ :=
    exists_surjective_filtrationDiagonal_and_finite_projective_intersectionStep_cutRow R D π
  obtain ⟨n, hn⟩ := Int.exists_forall_sub_mul_le (l := k) (c := fun _ ↦ -(z : ℤ))
    (b := fun _ ↦ 1) (by simp)
  filter_upwards [eventually_ge_atTop n] with l hl
  exact (hz _ (fun b ↦ by simpa only [Nat.cast_one, mul_one] using hn l hl b) s).1

variable (V : FiniteLocallyFreeSheaf (projectiveLine R))

/-- If the bundle at the reference cut is the negative twist of `V`,
moving that cut down by `n` periods at one end gives the Hilbert
polynomial of `V` at `n - 1`. The bound works simultaneously at all
primes, with no constancy assumption on the fibre invariants. -/
theorem eventually_rankAtStalk_intersectionStep_cutRow (g : E(k) ⊗ 𝒪(1) ≅ V.obj) (e : Fin 2) :
    ∀ᶠ n : ℤ in atTop, ∀ x : PrimeSpectrum R,
      (rankAtStalk (intersectionStep P shift(e,n)) x : ℤ) =
        fiberDegree V x + fiberRank V x * n := by
  filter_upwards [eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add_of_iso V g] with n hn
  obtain ⟨f⟩ := nonempty_iso_shift R D π s k e n
  let u := (cohomologyBaseLinearEquivOfIso R f 0).trans
    (cohomologyZeroEquivIntersectionStep R D π s shift(e,n))
  intro x
  rw [← rankAtStalk_eq_of_equiv u]
  exact hn x

end QPainleve.ToricQConnection.CyclicEndFlag
