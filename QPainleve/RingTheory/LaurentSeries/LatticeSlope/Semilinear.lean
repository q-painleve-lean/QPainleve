/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Splitting
import QPainleve.LinearAlgebra.Pi.Semilinear
import QPainleve.RingTheory.Noetherian.Semilinear
public import QPainleve.RingTheory.LaurentSeries.Noetherian

/-! # Splitting forward invariant Laurent submodules

The slope witnesses force both finiteness of the factors and
surjectivity of the operators. For semilinear operators, Noetherianity
then upgrades forward invariance to equality with the image.
-/

public section

open scoped LaurentSeries PowerSeries
open Function Submodule LinearMap

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {σ : R⸨X⸩ →+* R⸨X⸩}

/-- A semilinear operator admitting a lattice slope is injective over
a Noetherian coefficient ring. -/
theorem injective {N : Type*} [AddCommGroup N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] {T : N →ₛₗ[σ] N} {t : ℚ}
    (ht : HasLatticeSlope R T t) : Injective T := by
  have := ht.finite
  exact LinearMap.injective_of_surjective_semilinear ht.surjective

variable {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {F : ∀ i, M i →ₛₗ[σ] M i} {s : ι → ℚ}

/-- The simultaneous semilinear action maps a forward invariant submodule onto itself. -/
theorem image_eq_self_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i))
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S) :
    (fun (x : ∀ i, M i) i ↦ F i (x i)) '' (S : Set (∀ i, M i)) = S := by
  have (i : ι) : Module.Finite R⸨X⸩ (M i) := (hs i).finite
  have ht : Surjective (LinearMap.piMapₛₗ F) := by
    rw [coe_piMapₛₗ]
    exact Surjective.piMap fun i ↦ (hs i).surjective
  have hm : Set.MapsTo (piMapₛₗ F) S S := by rw [coe_piMapₛₗ]; exact hS
  have he := Submodule.image_eq_self_of_mapsTo ht hm
  rw [coe_piMapₛₗ] at he
  exact he

/-- A forward invariant submodule is closed under projection onto any
union of slope classes, including when several factors have the same slope. -/
theorem restrictProj_mem_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i))
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S)
    (U : Set ℚ) [DecidablePred fun i ↦ s i ∈ U] {x : ∀ i, M i} (hx : x ∈ S) :
    TauCeti.restrictProj R⸨X⸩ (fun i ↦ s i ∈ U) x ∈ S := by
  exact mapsTo_restrictProj (F := fun i ↦ (F i).toAddMonoidHom) hs
    (fun i ↦ (hs i).injective) (image_eq_self_of_mapsTo hs hS) U hx

/-- A forward invariant Laurent submodule is the sum of its intersections with
the slope summands. Repeated slopes contribute just one summand. -/
theorem eq_iSup_inf_range_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i))
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S) :
    S = ⨆ r : ℚ, S ⊓ LinearMap.range
      (TauCeti.restrictProj R⸨X⸩ (M := M) (fun i ↦ s i ∈ ({r} : Set ℚ))) := by
  exact eq_iSup_inf_range (F := fun i ↦ (F i).toAddMonoidHom) hs
    (fun i ↦ (hs i).injective) (image_eq_self_of_mapsTo hs hS)

/-- For semilinear operators of distinct slopes, forward invariance
suffices to split a submodule into the product of its projections. -/
theorem eq_pi_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hne : Injective s)
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S) :
    S = Submodule.pi Set.univ (fun i ↦ S.map (proj i)) := by
  exact eq_pi_of_injective (F := fun i ↦ (F i).toAddMonoidHom) hs
    (fun i ↦ (hs i).injective) (image_eq_self_of_mapsTo hs hS) hne

/-- It suffices to check forward invariance on a generating set. -/
theorem span_eq_pi_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hne : Injective s)
    {A : Set (∀ i, M i)}
    (h : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) A (span R⸨X⸩ A)) :
    span R⸨X⸩ A = Submodule.pi Set.univ (fun i ↦ (span R⸨X⸩ A).map (proj i)) := by
  apply eq_pi_of_mapsTo hs hne
  have h' : Set.MapsTo (piMapₛₗ F) A (span R⸨X⸩ A) := by
    rw [coe_piMapₛₗ]
    exact h
  have h'' := mapsTo_span h'
  rw [coe_piMapₛₗ, span_eq] at h''
  exact h''

end QPainleve.LaurentSeries.HasLatticeSlope
