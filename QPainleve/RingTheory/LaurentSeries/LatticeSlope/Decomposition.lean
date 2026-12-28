/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Basic
public import QPainleve.LinearAlgebra.Pi.Projection
import QPainleve.LinearAlgebra.Pi.Semiconj

/-!
# Canonical projectors of a Laurent slope decomposition

Horizontal maps preserve the projectors onto any set of slopes.
Consequently two decompositions of the same operator yield identical
projectors, even when they use different indexing types or subdivide
a single slope differently.
-/

public section

open scoped LaurentSeries PowerSeries
open TauCeti (restrictProj)
open Function LinearMap

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R : Type*} [CommRing R] {ι κ : Type*} {M : ι → Type*} {N : κ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module R⟦X⟧ (N j)] [∀ j, Module R⸨X⸩ (N j)]
    [∀ j, IsScalarTower R⟦X⟧ R⸨X⸩ (N j)]
    {F : ∀ i, M i → M i} {G : ∀ j, N j → N j} {s : ι → ℚ} {t : κ → ℚ}
    (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (ht : ∀ j, HasLatticeSlope R (G j) (t j))
    (hf : ∀ i, F i 0 = 0) (hg : ∀ j, Injective (G j))

include hf in
/-- An individual off-slope block of a horizontal map vanishes,
with no finiteness assumptions on the indexing sets. -/
theorem block_eq_zero [DecidableEq ι] {i : ι} {j : κ} {a b : ℚ}
    (hi : HasLatticeSlope R (F i) a) (hj : HasLatticeSlope R (G j) b)
    (hinj : Injective (G j)) {f : (∀ i, M i) →ₗ[R⸨X⸩] (∀ j, N j)}
    (h : Semiconj f (fun x i ↦ F i (x i)) (fun y j ↦ G j (y j)))
    (hne : a ≠ b) :
    proj j ∘ₗ f ∘ₗ single R⸨X⸩ M i = 0 :=
  hi.eq_zero_of_ne hj hinj (h.block hf j i) hne

include hs ht hf hg

variable [Finite ι]

open Classical in
/-- Every horizontal map out of a finite product respects the projection
onto any subset of slopes. -/
theorem comp_restrictProj {f : (∀ i, M i) →ₗ[R⸨X⸩] (∀ j, N j)}
    (h : Semiconj f (fun x i ↦ F i (x i)) (fun y j ↦ G j (y j))) (U : Set ℚ) :
    f ∘ₗ restrictProj (M := M) R⸨X⸩ (fun i ↦ i ∈ s ⁻¹' U) =
      restrictProj (M := N) R⸨X⸩ (fun j ↦ j ∈ t ⁻¹' U) ∘ₗ f := by
  classical
  refine (comp_restrictProj_eq_iff ..).mpr fun i j hij ↦
    block_eq_zero hf (hs i) (ht j) (hg j) h (fun he ↦ hij ?_)
  simp only [Set.mem_preimage, he]

variable {V : Type*} [AddCommGroup V] [Module R⸨X⸩ V] {A : V → V}
    {e : (∀ i, M i) ≃ₗ[R⸨X⸩] V} {d : (∀ j, N j) ≃ₗ[R⸨X⸩] V}
    (he : Semiconj e (fun x i ↦ F i (x i)) A)
    (hd : Semiconj d (fun y j ↦ G j (y j)) A)

include he hd

open Classical in
/-- The projectors in the ambient module agree for any two decompositions
of the operator, with the same or different indexing sets. -/
theorem conj_restrictProj_eq (U : Set ℚ) :
    e.conj (restrictProj (M := M) R⸨X⸩ (fun i ↦ i ∈ s ⁻¹' U)) =
      d.conj (restrictProj (M := N) R⸨X⸩ (fun j ↦ j ∈ t ⁻¹' U)) := by
  have hc : Semiconj (e.trans d.symm).toLinearMap
      (fun x i ↦ F i (x i)) (fun y j ↦ G j (y j)) := by
    exact he.trans (hd.inverse_left d.symm_apply_apply d.apply_symm_apply)
  have h := comp_restrictProj hs ht hf hg hc U
  apply LinearMap.ext
  intro x
  apply d.symm.injective
  simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
    LinearMap.congr_fun h (e.symm x)

open Classical in
/-- In particular, if slopes occur without repetition, the image of
each individual summand in the ambient module is unique. -/
theorem range_single_eq [DecidableEq ι] [DecidableEq κ]
    (hi : Injective s) (hj : Injective t) {i : ι} {j : κ} (hij : s i = t j) :
    range (e.toLinearMap ∘ₗ single R⸨X⸩ M i) = range (d.toLinearMap ∘ₗ single R⸨X⸩ N j) := by
  have h := congrArg LinearMap.range (conj_restrictProj_eq hs ht hf hg he hd {s i})
  have hs' : s ⁻¹' {s i} = {i} := by
    ext k
    exact hi.eq_iff
  have ht' : t ⁻¹' {s i} = {j} := by
    rw [hij]
    ext k
    exact hj.eq_iff
  rw [hs', ht'] at h
  simp only [LinearEquiv.conj_apply, range_comp, LinearEquiv.range, Submodule.map_top] at h
  rw [range_restrictProj_eq_iSup _ _ (Set.finite_singleton i),
    range_restrictProj_eq_iSup _ _ (Set.finite_singleton j)] at h
  simpa only [range_comp, Set.mem_singleton_iff, iSup_iSup_eq_left] using h

end QPainleve.LaurentSeries.HasLatticeSlope
