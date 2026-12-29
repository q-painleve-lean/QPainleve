/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.Gluing
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Module.SnakeLemma

/-!
# Gluing along short exact sequences

For an inclusion of diagrams inducing an isomorphism on the common module,
the local quotients measure the increase in Euler characteristic. They
are automatically finite if the larger diagram has finite global sections
and the smaller one has finite obstruction space. Neither diagram needs
injective restriction maps.
-/

public section

open Function Module Submodule

namespace LinearMap

variable {ι K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    {p : ∀ i, M i →ₗ[K] V} {q : ∀ i, N i →ₗ[K] W}
    {a : V →ₗ[K] W} {f : ∀ i, M i →ₗ[K] N i}

variable [Module.Finite K (ker (gluingDifference q))]
    [Module.Finite K ((ι → V) ⧸ range (gluingDifference p))]

/-- For a short exact sequence of diagrams, finiteness of the middle
global sections and the outer obstruction spaces suffices for additivity.
The quotient global sections are finite by the connecting sequence. -/
theorem finite_ker_and_index_gluingDifference_of_exact
    {U : Type*} [AddCommGroup U] [Module K U]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    {r : ∀ i, P i →ₗ[K] U} {b : W →ₗ[K] U} {g : ∀ i, N i →ₗ[K] P i}
    [Module.Finite K ((ι → U) ⧸ range (gluingDifference r))]
    (hab : Exact a b) (hfg : ∀ i, Exact (f i) (g i))
    (ha : Injective a) (hb : Surjective b)
    (hf : ∀ i, Injective (f i)) (hg : ∀ i, Surjective (g i))
    (h : ∀ i, a ∘ₗ p i = q i ∘ₗ f i) (h' : ∀ i, b ∘ₗ q i = r i ∘ₗ g i) :
    Module.Finite K (ker (gluingDifference r)) ∧
      (gluingDifference q).index = (gluingDifference p).index + (gluingDifference r).index := by
  have ht := hab.prodMap (exact_piMap_iff.mpr hfg)
  have hd := exact_piMap_iff.mpr (fun _ : ι ↦ hab)
  have hi : Injective (a.prodMap (piMap f)) := ha.prodMap (Injective.piMap hf)
  have hs : Surjective (b.prodMap (piMap g)) := hb.prodMap (Surjective.piMap hg)
  have hi' : Injective (piMap (fun _ : ι ↦ a)) := Injective.piMap fun _ ↦ ha
  have hs' : Surjective (piMap (fun _ : ι ↦ b)) := Surjective.piMap fun _ ↦ hb
  have h₁ : piMap (fun _ : ι ↦ a) ∘ₗ gluingDifference p =
      gluingDifference q ∘ₗ a.prodMap (piMap f) := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simpa using congrArg (fun z ↦ a x.1 - z) (LinearMap.congr_fun (h i) (x.2 i))
  have h₂ : piMap (fun _ : ι ↦ b) ∘ₗ gluingDifference q =
      gluingDifference r ∘ₗ b.prodMap (piMap g) := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simpa using congrArg (fun z ↦ b x.1 - z) (LinearMap.congr_fun (h' i) (x.2 i))
  have := finiteDimensional_ker₁_of_finiteDimensional_ker₂ hi h₁
  have := finiteDimensional_ker₃_of_finiteDimensional_ker₂_coker₁ ht hd hs hi' h₁ h₂
  exact ⟨inferInstance, index_eq_add_of_exact ht hd hi hs hi' hs' h₁ h₂⟩

variable (ha : Bijective a) (hf : ∀ i, Injective (f i))
    (h : ∀ i, a ∘ₗ p i = q i ∘ₗ f i)

include ha hf h

/-- If the common module is unchanged, the product of the local quotients
is finite dimensional. Its dimension is the increase in gluing index. -/
theorem finite_and_index_gluingDifference_of_bijective :
    Module.Finite K (∀ i, N i ⧸ range (f i)) ∧
      (gluingDifference q).index =
        (gluingDifference p).index + finrank K (∀ i, N i ⧸ range (f i)) := by
  let r (i : ι) : (N i ⧸ range (f i)) →ₗ[K] (⊥ : Submodule K W) := 0
  obtain ⟨hk, hi⟩ := finite_ker_and_index_gluingDifference_of_exact (r := r)
    ((exact_zero_iff_surjective _ a).mpr ha.surjective)
    (fun i ↦ (f i).exact_map_mkQ_range) ha.injective
    (fun y ↦ ⟨0, Subsingleton.elim _ y⟩) hf
    (fun i ↦ (range (f i)).mkQ_surjective) h (fun i ↦ Subsingleton.elim _ _)
  have hz : gluingDifference r = 0 := Subsingleton.elim _ _
  rw [hz, ker_zero] at hk
  let e : (⊤ : Submodule K ((⊥ : Submodule K W) × (∀ i, N i ⧸ range (f i)))) ≃ₗ[K]
      (∀ i, N i ⧸ range (f i)) := Submodule.topEquiv.trans LinearEquiv.uniqueProd
  refine ⟨Module.Finite.of_surjective _ e.surjective, ?_⟩
  rw [index_of_surjective (show Surjective (gluingDifference r) from
    fun y ↦ ⟨0, Subsingleton.elim _ y⟩), hz, ker_zero, e.finrank_eq] at hi
  exact hi

/-- An inclusion over an isomorphism increases the gluing index, strictly
unless every local map is an isomorphism. -/
theorem index_gluingDifference_le_and_eq_iff_of_bijective :
    (gluingDifference p).index ≤ (gluingDifference q).index ∧
      ((gluingDifference p).index = (gluingDifference q).index ↔ ∀ i, Bijective (f i)) := by
  obtain ⟨hfin, hi⟩ := finite_and_index_gluingDifference_of_bijective ha hf h
  rw [hi]
  refine ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), ?_⟩
  rw [left_eq_add, Nat.cast_eq_zero, finrank_zero_iff]
  simp only [Bijective, hf, true_and, ← range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  exact ⟨fun _ i ↦ (surjective_eval (β := fun j ↦ N j ⧸ range (f j)) i).subsingleton,
    fun _ ↦ inferInstance⟩

end LinearMap
