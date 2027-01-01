/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Decomposition
public import QPainleve.RingTheory.TensorProduct.Components

/-!
# Scalar extension of slope components

A comparison of two decomposed operators may group equal slopes differently
on the two sides. Restriction to a set of slopes gives a base change
whenever the whole horizontal map does.
-/

public section

open scoped LaurentSeries PowerSeries
open TauCeti (restrictProj)
open Function LinearMap

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R⸨X⸩ S⸨X⸩]
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hφ : ∀ c, algebraMap R⸨X⸩ S⸨X⸩ (algebraMap R⟦X⟧ R⸨X⸩ c) =
      algebraMap S⟦X⟧ S⸨X⸩ (φ c))
    {ι κ : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {F : ∀ i, M i → M i} {s : ι → ℚ}
    (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hf : ∀ i, F i 0 = 0)

variable {N : κ → Type*} [∀ j, AddCommGroup (N j)]
    [∀ j, Module S⟦X⟧ (N j)] [∀ j, Module S⸨X⸩ (N j)]
    [∀ j, IsScalarTower S⟦X⟧ S⸨X⸩ (N j)] [∀ j, Module R⸨X⸩ (N j)]
    [∀ j, IsScalarTower R⸨X⸩ S⸨X⸩ (N j)]
    {G : ∀ j, N j → N j} {t : κ → ℚ}
    (ht : ∀ j, HasLatticeSlope S (G j) (t j)) (hg : ∀ j, Injective (G j))
    {V W : Type*} [AddCommGroup V] [Module R⸨X⸩ V] [AddCommGroup W]
    [Module S⸨X⸩ W] [Module R⸨X⸩ W] [IsScalarTower R⸨X⸩ S⸨X⸩ W]
    {A : V → V} {B : W → W}
    {e : (∀ i, M i) ≃ₗ[R⸨X⸩] V} {d : (∀ j, N j) ≃ₗ[S⸨X⸩] W}
    (he : Semiconj e (fun x i ↦ F i (x i)) A)
    (hd : Semiconj d (fun y j ↦ G j (y j)) B)

variable [Finite ι] {f : V →ₗ[R⸨X⸩] W} (h : Semiconj f A B)
    (U : Set ℚ) [DecidablePred fun i ↦ s i ∈ U] [DecidablePred fun j ↦ t j ∈ U]

include hx hφ hs hf ht hg he hd h

/-- Every group of slopes pulls back under a horizontal base change,
including when either decomposition has repeated slopes. -/
theorem existsUnique_isBaseChange_range (hb : IsBaseChange S⸨X⸩ f) :
    ∃! u : range (e.conj (restrictProj (M := M) R⸨X⸩ (fun i ↦ s i ∈ U))) →ₗ[R⸨X⸩]
        range (d.conj (restrictProj (M := N) S⸨X⸩ (fun j ↦ t j ∈ U))),
      IsBaseChange S⸨X⸩ u ∧ ∀ x, (u x : W) = f x := by
  have hc := semiconj_conj_restrictProj hs hf hx ht hg hφ he hd h U
  have hp := isProj_conj_restrictProj e (fun i ↦ s i ∈ U)
  have hq := isProj_conj_restrictProj d (fun j ↦ t j ∈ U)
  exact hb.existsUnique_of_isProj hp hq hc

end QPainleve.LaurentSeries.HasLatticeSlope
