/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Basic
import QPainleve.RingTheory.FittingIdeal.Kernel.Uniqueness

/-!
# The solution line inducing an isomorphism and respecting flags

Given a presentation of candidate maps, use one evaluation to test
invertibility and possibly different evaluations to impose the flag
conditions on the relevant finite quotients.
-/

public section

open Function Module Submodule TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N X Y ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (d : M →ₗ[R] N) (a : M →ₗ[R] X →ₗ[R] Y) (b : ∀ i, M →ₗ[R] V i →ₗ[R] W i)
    (P : ∀ i, Submodule R (V i)) (Q : ∀ i, Submodule R (W i))
    [∀ i, Projective R (W i ⧸ Q i)] (S : Type u) [CommRing S] [Algebra R S]
    [Module.Finite S (S ⊗[R] X)] [Module.Finite S (S ⊗[R] Y)]
    [Projective S (S ⊗[R] Y)] [FaithfulSMul S (S ⊗[R] Y)]

/-- When geometric solution spaces have dimension at most one and every
nonzero geometric solution acts invertibly, the augmented Fitting ideal
cuts out the existence of a unique solution line inducing an isomorphism
and carrying all the prescribed source stages into the target stages. -/
theorem existsUnique_invertible_bijective_lift_map₂_le_iff
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (ha : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x : K ⊗[R] M, x ∈ ker (d.baseChange K) → x ≠ 0 →
        Bijective (a.baseChange₂ K x)) :
    (∃! L : Submodule S (S ⊗[R] M), L ≤ ker (d.baseChange S) ∧ Module.Invertible S L ∧
      Bijective (TensorProduct.lift ((a.baseChange₂ S).comp L.subtype)) ∧
      ∀ i, map₂ ((b i).baseChange₂ S) L ((P i).baseChange S) ≤ (Q i).baseChange S) ↔
      fittingIdeal R (Dual R M ⧸ (range d.dualMap ⊔ ⨆ i, (b i).inclusionRelations (P i) (Q i))) 0 ≤
        RingHom.ker (algebraMap R S) := by
  rw [fittingIdeal_sup_inclusionRelations_le_ker_iff d b P Q S hd]
  constructor
  · rintro ⟨L, ⟨hl, _, he, hf⟩, _⟩
    obtain rfl := d.eq_ker_baseChange_of_surjective_lift a S hd ha hl he.2
    exact ⟨(d.bijective_lift_ker_baseChange_iff_fittingIdeal_le_ker a S hd ha).mp he, hf⟩
  · rintro ⟨h, hf⟩
    obtain ⟨L, ⟨hl, hi, he⟩, hu⟩ :=
      (d.existsUnique_invertible_bijective_lift_iff_fittingIdeal_le_ker a S hd ha).mpr h
    obtain rfl := d.eq_ker_baseChange_of_surjective_lift a S hd ha hl he.2
    exact ⟨_, ⟨hl, hi, he, hf⟩, fun _ h ↦ hu _ ⟨h.1, h.2.1, h.2.2.1⟩⟩

end LinearMap
