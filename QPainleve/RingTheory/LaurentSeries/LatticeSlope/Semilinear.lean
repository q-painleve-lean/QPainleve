/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Splitting
import QPainleve.Algebra.Module.Submodule.Noetherian
import Mathlib.RingTheory.PowerSeries.Ideal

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
    {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {F : ∀ i, M i →ₛₗ[σ] M i} {s : ι → ℚ}

private theorem invariant (hs : ∀ i, HasLatticeSlope R (F i) (s i))
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S) :
    (∀ i, Injective (F i)) ∧ (fun x i ↦ F i (x i)) '' (S : Set (∀ i, M i)) = S := by
  let T : (∀ i, M i) →ₛₗ[σ] (∀ i, M i) :=
    { toFun := fun x i ↦ F i (x i)
      map_add' := fun x y ↦ funext fun i ↦ map_add (F i) (x i) (y i)
      map_smul' := fun c x ↦ funext fun i ↦ map_smulₛₗ (F i) c (x i) }
  have : IsNoetherianRing R⸨X⸩ :=
    IsLocalization.isNoetherianRing (Submonoid.powers (PowerSeries.X : R⟦X⟧)) _ inferInstance
  have (i : ι) : Module.Finite R⸨X⸩ (M i) := (hs i).finite
  have ht : Surjective T := by
    intro x
    choose y hy using fun i ↦ (hs i).surjective (x i)
    exact ⟨y, funext hy⟩
  exact ⟨fun i ↦ LinearMap.injective_of_surjective_semilinear (hs i).surjective,
    image_eq_self_of_mapsTo ht hS⟩

/-- A forward invariant submodule is closed under projection onto any
union of slope classes, including when several factors have the same slope. -/
theorem restrictProj_mem_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i))
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S)
    (U : Set ℚ) [DecidablePred fun i ↦ s i ∈ U] {x : ∀ i, M i} (hx : x ∈ S) :
    TauCeti.restrictProj R⸨X⸩ (fun i ↦ s i ∈ U) x ∈ S := by
  obtain ⟨hi, he⟩ := invariant hs hS
  exact mapsTo_restrictProj (F := fun i ↦ (F i).toAddMonoidHom) hs hi he U hx

/-- For semilinear operators of distinct slopes, forward invariance
suffices to split a submodule into the product of its projections. -/
theorem eq_pi_of_mapsTo (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hne : Injective s)
    {S : Submodule R⸨X⸩ (∀ i, M i)} (hS : Set.MapsTo (fun (x : ∀ i, M i) i ↦ F i (x i)) S S) :
    S = Submodule.pi Set.univ (fun i ↦ S.map (proj i)) := by
  obtain ⟨hi, he⟩ := invariant hs hS
  exact eq_pi_of_injective (F := fun i ↦ (F i).toAddMonoidHom) hs hi he hne

end QPainleve.LaurentSeries.HasLatticeSlope
