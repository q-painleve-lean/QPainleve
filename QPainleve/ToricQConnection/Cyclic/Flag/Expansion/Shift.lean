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

end QPainleve.ToricQConnection.CyclicEndFlag
