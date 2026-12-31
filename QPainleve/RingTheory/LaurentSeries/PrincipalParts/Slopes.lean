/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Semilinear
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Lifting
import QPainleve.LinearAlgebra.Pi.Semilinear

/-! # Principal parts of forward invariant expansions at distinct slopes -/

public section

open scoped LaurentSeries PowerSeries Pointwise
open LinearMap Function Submodule TauCeti.LaurentSeries

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R : Type*} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {σ : R⸨X⸩ →+* R⸨X⸩} {G : ∀ i, M i →ₛₗ[σ] M i} {s : ι → ℚ}
    (hs : ∀ i, HasLatticeSlope R (G i) (s i)) (hne : Injective s)

include hs hne in
/-- It suffices to check forward invariance on a generating set. -/
theorem span_eq_pi_of_mapsTo {A : Set (∀ i, M i)}
    (h : Set.MapsTo (fun (x : ∀ i, M i) i ↦ G i (x i)) A (span R⸨X⸩ A)) :
    span R⸨X⸩ A = Submodule.pi Set.univ (fun i ↦ (span R⸨X⸩ A).map (proj i)) := by
  apply eq_pi_of_mapsTo hs hne
  have h' : Set.MapsTo (piMapₛₗ G) A (span R⸨X⸩ A) := by
    rw [coe_piMapₛₗ]
    exact h
  have h'' := mapsTo_span h'
  rw [coe_piMapₛₗ, span_eq] at h''
  exact h''

variable [∀ i, Module R (M i)] [∀ i, IsScalarTower R R⸨X⸩ (M i)]
    {W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Submodule R W} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {f : W →ₗ[R] ∀ i, M i}

include hs hne in
/-- For distinct slopes it suffices to know that the series action
sends the expansions into their span and that the local variable
acts onto the expansion image.
The lattices used for approximation can differ from the slope witnesses. -/
theorem surjective_pi_mkQ_of_mapsTo_range
    (hg : Set.MapsTo (fun (x : ∀ i, M i) i ↦ G i (x i)) (Set.range f)
      (span R⸨X⸩ (Set.range f)))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hL : ∀ i w, f w i ∈ span R⸨X⸩ (L i : Set (M i)))
    (hp : ∀ i w, f w i ∈ L i → w ∈ P i) :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) :=
  surjective_pi_mkQ_of_span_eq_pi_map_proj hz hL hp (span_eq_pi_of_mapsTo hs hne hg)

end QPainleve.LaurentSeries.HasLatticeSlope
