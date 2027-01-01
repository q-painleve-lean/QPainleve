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
whenever the whole horizontal map does. For distinct slopes indexed in
parallel, the converse holds as well.
-/

public section

open scoped LaurentSeries PowerSeries
open TauCeti (restrictProj)
open Function LinearMap

namespace QPainleve.LaurentSeries.HasLatticeSlope

private theorem isProj_conj_restrictProj {K ι V : Type*} [CommSemiring K] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)] [AddCommMonoid V] [Module K V]
    (e : (∀ i, M i) ≃ₗ[K] V)
    (p : ι → Prop) [DecidablePred p] :
    IsProj (range (e.conj (restrictProj (M := M) K p)))
      (e.conj (restrictProj (M := M) K p)) := by
  refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  congr 1
  funext i
  by_cases hi : p i <;> simp [hi]

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R⸨X⸩ S⸨X⸩]
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hφ : ∀ c, algebraMap R⸨X⸩ S⸨X⸩ (algebraMap R⟦X⟧ R⸨X⸩ c) =
      algebraMap S⟦X⟧ S⸨X⸩ (φ c))
    {ι κ : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {F : ∀ i, M i → M i} {s : ι → ℚ}
    (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hf : ∀ i, F i 0 = 0)

section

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

end

variable [Finite ι] [DecidableEq ι] {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module S⟦X⟧ (N i)] [∀ i, Module S⸨X⸩ (N i)]
    [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N i)] [∀ i, Module R⸨X⸩ (N i)]
    {G : ∀ i, N i → N i}
    (ht : ∀ i, HasLatticeSlope S (G i) (s i)) (hg : ∀ i, Injective (G i))
    (hsep : Injective s) {f : (∀ i, M i) →ₗ[R⸨X⸩] (∀ i, N i)}
    (h : Semiconj f (fun x i ↦ F i (x i)) (fun y i ↦ G i (y i)))

include hx hs hf ht hg hsep h

omit [Algebra R⸨X⸩ S⸨X⸩] in
/-- With one factor per slope the comparison is diagonal. -/
theorem eq_piMap (hl : ∀ i c x, algebraMap R⟦X⟧ R⸨X⸩ c • x = φ c • (x : N i)) :
    f = piMap fun i ↦ proj i ∘ₗ f ∘ₗ single R⸨X⸩ M i := by
  classical
  apply LinearMap.ext
  intro x
  funext i
  have hp := comp_restrictProj_of_map_X hs hf hx hl ht hg h {s i}
  have he : restrictProj (M := M) R⸨X⸩ (fun j ↦ s j ∈ ({s i} : Set ℚ)) x =
      Pi.single i (x i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hsep.eq_iff, hj]
  have hi := congrFun (LinearMap.congr_fun hp x) i
  rw [LinearMap.comp_apply, he, LinearMap.comp_apply, TauCeti.restrictProj_apply,
    ite_eq_left (Set.mem_singleton _)] at hi
  exact hi.symm

include hφ in
/-- For distinct slopes the base-change property is equivalent to its
restriction to each diagonal block. -/
theorem isBaseChange_iff [∀ i, IsScalarTower R⸨X⸩ S⸨X⸩ (N i)] :
    IsBaseChange S⸨X⸩ f ↔ ∀ i, IsBaseChange S⸨X⸩ (proj i ∘ₗ f ∘ₗ single R⸨X⸩ M i) := by
  have he := eq_piMap hx hs hf ht hg hsep h (fun i c x ↦ by
    rw [← algebraMap_smul S⸨X⸩, hφ, algebraMap_smul])
  exact (congrArg (IsBaseChange S⸨X⸩) he).to_iff.trans (IsBaseChange.piMap_iff _)

end QPainleve.LaurentSeries.HasLatticeSlope
