/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Inclusion
public import QPainleve.RingTheory.FittingIdeal.Kernel.Local

/-! # Isomorphisms satisfying flags on a single fppf cover

The map used to test invertibility may differ from every map used to
compare the flags. All stages must be respected by the same solution.
-/

public section

open Function Module TauCeti TensorProduct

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
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (ha : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x : K ⊗[R] M, x ∈ ker (d.baseChange K) → x ≠ 0 →
        Bijective (a.baseChange₂ K x))

local notation "I" => fittingIdeal R
  (Dual R M ⧸ (range d.dualMap ⊔ ⨆ i, inclusionRelations (b i) (P i) (Q i))) 0

include hd ha

/-- A single parameter inducing an isomorphism under `a` and carrying
all source stages into their targets under the corresponding `b i` exists
fppf locally exactly on the augmented Fitting locus. -/
theorem exists_fppf_bijective_map_le_iff_fittingIdeal_le_ker :
    (∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra R T)
      (_ : IsScalarTower R S T), Module.FaithfullyFlat S T ∧ Algebra.FinitePresentation S T ∧
        ∃ x ∈ ker (d.baseChange T), Bijective (a.baseChange₂ T x) ∧
          ∀ i, ((P i).baseChange T).map ((b i).baseChange₂ T x) ≤ (Q i).baseChange T) ↔
      I ≤ RingHom.ker (algebraMap R S) := by
  simp_rw [← forall_mem_iSup_inclusionRelations_baseChange_eq_zero_iff]
  exact d.exists_fppf_bijective_iff_fittingIdeal_range_dualMap_sup_le_ker _ S hd a ha

end LinearMap
