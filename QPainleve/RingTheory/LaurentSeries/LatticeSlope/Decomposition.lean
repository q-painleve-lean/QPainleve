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

section

variable {S : Type*} [CommRing S]

include hf in
/-- An individual off-slope block vanishes under a parameter-preserving change
of coefficients. Neither product needs to be finite, and compatibility of the
scalar actions is needed only at the selected target. -/
theorem block_eq_zero [DecidableEq ι] {i : ι} {j : κ} {a b : ℚ}
    {V : κ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module S⟦X⟧ (V j)]
    [∀ j, Module S⸨X⸩ (V j)] [∀ j, IsScalarTower S⟦X⟧ S⸨X⸩ (V j)]
    [∀ j, Module R⸨X⸩ (V j)] {H : ∀ j, V j → V j}
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hl : ∀ c x, algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • (x : V j))
    (hi : HasLatticeSlope R (F i) a) (hj : HasLatticeSlope S (H j) b)
    (hinj : Injective (H j)) {f : (∀ i, M i) →ₗ[R⸨X⸩] (∀ j, V j)}
    (h : Semiconj f (fun x i ↦ F i (x i)) (fun y j ↦ H j (y j)))
    (hne : a ≠ b) :
    proj j ∘ₗ f ∘ₗ single R⸨X⸩ M i = 0 :=
  hi.eq_zero_of_ne_of_map_X hx hl hj hinj (h.block hf j i) hne

include hs hf in
/-- A horizontal comparison is diagonal if no source slope occurs at
a different index on the target. Matching slopes on the diagonal are
not required. -/
theorem eq_piMap [Finite ι] [DecidableEq ι]
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module S⟦X⟧ (V i)] [∀ i, Module S⸨X⸩ (V i)]
    [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (V i)] [∀ i, Module R⸨X⸩ (V i)]
    {H : ∀ i, V i → V i} {u : ι → ℚ}
    (ht : ∀ i, HasLatticeSlope S (H i) (u i)) (hg : ∀ i, Injective (H i))
    (hsep : ∀ i j, i ≠ j → s i ≠ u j) {f : (∀ i, M i) →ₗ[R⸨X⸩] (∀ i, V i)}
    (h : Semiconj f (fun x i ↦ F i (x i)) (fun y i ↦ H i (y i)))
    (hl : ∀ i c x, algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • (x : V i)) :
    f = piMap fun i ↦ proj i ∘ₗ f ∘ₗ single R⸨X⸩ M i := by
  apply LinearMap.pi_ext
  intro i x
  funext j
  by_cases hij : i = j
  · subst j
    simp [LinearMap.piMap]
  · have he := block_eq_zero hf hx (hl j) (hs i) (ht j) (hg j) h (hsep i j hij)
    simpa [LinearMap.piMap, Ne.symm hij] using LinearMap.congr_fun he x

end

section

variable {S : Type*} [CommRing S] {V : κ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module S⟦X⟧ (V j)] [∀ j, Module S⸨X⸩ (V j)]
    [∀ j, IsScalarTower S⟦X⟧ S⸨X⸩ (V j)] [∀ j, Module R⸨X⸩ (V j)]
    {H : ∀ j, V j → V j}
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hφ : ∀ j c x, algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • (x : V j))
    (hV : ∀ j, HasLatticeSlope S (H j) (t j)) (hi : ∀ j, Injective (H j))

include hs hV hf hi hx hφ in
/-- Slope projectors commute with horizontal comparisons across a
parameter-preserving change of scalars. No matching of the individual
factors within a given slope is necessary. -/
theorem comp_restrictProj_of_map_X [Finite ι] {f : (∀ i, M i) →ₗ[R⸨X⸩] (∀ j, V j)}
    (h : Semiconj f (fun x i ↦ F i (x i)) (fun y j ↦ H j (y j))) (U : Set ℚ)
    [DecidablePred fun i ↦ s i ∈ U] [DecidablePred fun j ↦ t j ∈ U] :
    f ∘ₗ restrictProj (M := M) R⸨X⸩ (fun i ↦ s i ∈ U) =
      restrictProj (M := V) R⸨X⸩ (fun j ↦ t j ∈ U) ∘ₗ f := by
  classical
  refine (comp_restrictProj_eq_iff ..).mpr fun i j hij ↦
    block_eq_zero hf hx (hφ j) (hs i) (hV j) (hi j) h
      (fun he ↦ hij ?_)
  simp only [he]

include hs hf hx hV hi in
/-- A horizontal map intertwines the ambient slope projectors across a
parameter-preserving change of scalars. -/
theorem semiconj_conj_restrictProj [Finite ι] [Algebra R⸨X⸩ S⸨X⸩]
    [∀ j, IsScalarTower R⸨X⸩ S⸨X⸩ (V j)]
    (hmap : ∀ c, algebraMap R⸨X⸩ S⸨X⸩ (algebraMap R⟦X⟧ R⸨X⸩ c) =
      algebraMap S⟦X⟧ S⸨X⸩ (φ c))
    {W W' : Type*} [AddCommGroup W] [Module R⸨X⸩ W] [AddCommGroup W']
    [Module S⸨X⸩ W'] [Module R⸨X⸩ W'] [IsScalarTower R⸨X⸩ S⸨X⸩ W']
    {A : W → W} {B : W' → W'} {f : W →ₗ[R⸨X⸩] W'}
    {e : (∀ i, M i) ≃ₗ[R⸨X⸩] W} {d : (∀ j, V j) ≃ₗ[S⸨X⸩] W'}
    (he : Semiconj e (fun x i ↦ F i (x i)) A)
    (hd : Semiconj d (fun y j ↦ H j (y j)) B) (h : Semiconj f A B)
    (U : Set ℚ) [DecidablePred fun i ↦ s i ∈ U] [DecidablePred fun j ↦ t j ∈ U] :
    Semiconj f (e.conj (restrictProj (M := M) R⸨X⸩ (fun i ↦ s i ∈ U)))
      (d.conj (restrictProj (M := V) S⸨X⸩ (fun j ↦ t j ∈ U))) := by
  have hc : Semiconj ((d.symm.restrictScalars R⸨X⸩).toLinearMap ∘ₗ f ∘ₗ e.toLinearMap)
      (fun x i ↦ F i (x i)) (fun y j ↦ H j (y j)) :=
    (he.trans h).trans (hd.inverse_left d.symm_apply_apply d.apply_symm_apply)
  have hl (j : κ) (c : R⟦X⟧) (x : V j) :
      algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • x := by
    rw [← algebraMap_smul S⸨X⸩, hmap, algebraMap_smul]
  have hp := comp_restrictProj_of_map_X hs hf hx hl hV hi hc U
  intro x
  apply d.symm.injective
  funext j
  simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply,
    TauCeti.restrictProj_apply] using congrFun (LinearMap.congr_fun hp (e.symm x)) j

end

include hs ht hf hg

variable [Finite ι]

variable {V : Type*} [AddCommGroup V] [Module R⸨X⸩ V] {A : V → V}
    {e : (∀ i, M i) ≃ₗ[R⸨X⸩] V} {d : (∀ j, N j) ≃ₗ[R⸨X⸩] V}
    (he : Semiconj e (fun x i ↦ F i (x i)) A)
    (hd : Semiconj d (fun y j ↦ G j (y j)) A)

include he hd

/-- The projectors in the ambient module agree for any two decompositions
of the operator, with the same or different indexing sets. -/
theorem conj_restrictProj_eq (U : Set ℚ)
    [DecidablePred fun i ↦ s i ∈ U] [DecidablePred fun j ↦ t j ∈ U] :
    e.conj (restrictProj (M := M) R⸨X⸩ (fun i ↦ s i ∈ U)) =
      d.conj (restrictProj (M := N) R⸨X⸩ (fun j ↦ t j ∈ U)) := by
  exact LinearMap.ext (semiconj_conj_restrictProj hs hf (φ := RingHom.id R⟦X⟧) rfl ht hg
    (fun c ↦ by simp) he hd (f := LinearMap.id) (fun _ ↦ rfl) U)

/-- In particular, if a slope occurs once on each side, the two
summands have the same image in the ambient module. -/
theorem range_single_eq [DecidableEq ι] [DecidableEq κ]
    {i : ι} {j : κ} (hi : ∀ k, s k = s i → k = i) (hj : ∀ k, t k = t j → k = j)
    (hij : s i = t j) :
    range (e.toLinearMap ∘ₗ single R⸨X⸩ M i) = range (d.toLinearMap ∘ₗ single R⸨X⸩ N j) := by
  classical
  have h := congrArg LinearMap.range (conj_restrictProj_eq hs ht hf hg he hd {s i})
  simp only [LinearEquiv.conj_apply, range_comp, LinearEquiv.range, Submodule.map_top] at h
  rw [restrictProj_eq_single_comp_proj _ _ i hi, hij,
    restrictProj_eq_single_comp_proj _ _ j hj, range_comp_of_range_eq_top _
      (range_eq_top.mpr (Function.surjective_eval i)), range_comp_of_range_eq_top _
      (range_eq_top.mpr (Function.surjective_eval j))] at h
  simpa only [range_comp] using h

end QPainleve.LaurentSeries.HasLatticeSlope
