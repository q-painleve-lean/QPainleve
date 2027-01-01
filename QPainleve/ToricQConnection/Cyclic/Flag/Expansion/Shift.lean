/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Lifting

/-!
# Shifts and approximation at one cyclic end

All rows at an end are expansions of a common module of sections. Translation
only uses the coordinate action. Simultaneous approximation uses the span
of the joint expansion, even when individual projections have kernels.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries Submodule Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

local notation "z(" A ")" => (unitX : A⸨X⸩ˣ)

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (D : CyclicEndFlag p F m a t d L)
    {V : Type*} [AddCommMonoid V] [Module R V]
    {U : Type*} [AddCommMonoid U] [Module R U]
    {T : V →ₗ[R] U} {f : V →ₗ[R] M} {g : U →ₗ[R] M} {b : ℤ}
    (h : ∀ x, g (T x) = z(R) ^ b • f x) (n : ℤ) (j : Fin (r + 1))

include h

/-- Comparison under a coordinate monomial, with no injectivity or
surjectivity assumption on the map of sections. -/
theorem comap_expansionStep :
    (D.expansionStep g (n + m * b) j).comap T = D.expansionStep f n j := by
  ext x
  rw [mem_comap, mem_expansionStep, mem_expansionStep, h,
    ← ProjectiveLattice.mem_toSubmodule, ← ProjectiveLattice.mem_toSubmodule,
    lattice_add_mul_period]
  erw [mem_pointwise_smul_iff_inv_smul_mem (g := z(R) ^ b), inv_smul_smul]

/-- A surjective comparison translates the row by the corresponding
multiple of its own period. -/
theorem map_expansionStep (hT : Function.Surjective T) :
    (D.expansionStep f n j).map T = D.expansionStep g (n + m * b) j := by
  rw [← D.comap_expansionStep h n j, map_comap_eq_of_surjective hT]

end

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))

section

variable {V : Type*} [AddCommMonoid V] [Module R V]
    (f : ∀ i, V →ₗ[R] M i)

/-- The diagonal intersection at one end is the preimage of the product
of its formal bounds. -/
@[simp] theorem intersectionStep_expansionStep (k : ι → ℤ) (s : ∀ i, Fin (r i + 1)) :
    intersectionStep (fun i n ↦ (D i).expansionStep (f i) n (s i)) k =
      jointPreimage D (LinearMap.pi f) k s := by
  ext x
  simp [mem_intersectionStep]

end

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable {W : Type*} [AddCommGroup W] [Module R W] [Finite ι] {f : ∀ i, W →ₗ[R] M i}

local notation "π" => LinearMap.pi f

/-- A split Laurent span suffices to realize simultaneous residues of
sections at this end. Individual expansions may have kernels. -/
theorem surjective_pi_mkQ_expansionStep
    (hz : z(R) • Set.range (π) = Set.range (π))
    (hf : span R⸨X⸩ (Set.range (π)) =
      Submodule.pi Set.univ (fun i ↦
        (span R⸨X⸩ (Set.range (π))).map (LinearMap.proj i)))
    (k : ι → ℤ) (s : ∀ i, Fin (r i + 1)) :
    Function.Surjective (LinearMap.pi fun i ↦ ((D i).expansionStep (f i) (k i) (s i)).mkQ) := by
  refine surjective_pi_mkQ_of_span_eq_pi_map_proj
    (L := fun i ↦ ((D i).lattice (k i) (s i)).toSubmodule) hz ?_
    (fun i x h ↦ (mem_expansionStep _ _).mpr h) hf
  intro i x
  rw [((D i).lattice (k i) (s i)).span_eq_top]
  exact mem_top

/-- The interval between two simultaneous cuts is finite projective.
Integer endpoints may coincide, in which case only the flag positions
affect the contribution of the corresponding row. -/
theorem finite_projective_rankAtStalk_intersectionStep
    (hz : z(R) • Set.range (π) = Set.range (π)) (hf : span R⸨X⸩ (Set.range (π)) = ⊤)
    {k l : ι → ℤ} (h : k ≤ l) (s v : ∀ i, Fin (r i + 1))
    (hv : ∀ i, k i = l i → (D i).lattice (k i) (v i) ≤ (D i).lattice (k i) (s i)) :
    let U := intersectionStep (fun i n ↦ (D i).expansionStep (f i) n (s i)) k
    let V := intersectionStep (fun i n ↦ (D i).expansionStep (f i) n (v i)) l
    V ≤ U ∧ Module.Finite R (U.Subquotient V) ∧ Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x =
        ∑ᶠ i, cyclicJetRank (d i) (l i - k i).toNat (s i) (v i) := by
  let n i := (l i - k i).toNat
  have he : (fun i ↦ k i + (n i : ℤ)) = l := by
    funext i
    rw [show (n i : ℤ) = l i - k i from Int.toNat_of_nonneg (sub_nonneg.mpr (h i))]
    exact add_sub_cancel _ _
  have H := finite_projective_rankAtStalk_jointSubquotient D hz hf (k := k) (s := v) (j := s)
    n (fun i hi ↦
      hv i ((h i).antisymm (sub_nonpos.mp (Int.toNat_eq_zero.mp hi))))
  dsimp only at H ⊢
  rw [he] at H
  rw [intersectionStep_expansionStep, intersectionStep_expansionStep]
  exact H

end QPainleve.ToricQConnection.CyclicEndFlag
