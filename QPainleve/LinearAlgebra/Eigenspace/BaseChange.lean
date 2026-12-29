/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Independent
import QPainleve.Order.SupIndep

/-! # Base change of split primary components -/

public section

open TensorProduct Module.End Submodule

variable {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} (P : Submodule R M)
    {a : ι → R}

/-- The image of a generalized eigenspace under any scalar extension
is contained in the corresponding generalized eigenspace. -/
theorem Module.End.baseChange_genEigenspace_le (S : Type*) [CommRing S] [Algebra R S]
    (T : Module.End R M) (μ : R) (n : ℕ∞) :
    (T.genEigenspace μ n).baseChange S ≤
      genEigenspace (T.baseChange S) (algebraMap R S μ) n := by
  rw [Submodule.baseChange_le_iff_le_comap]
  intro x hx
  obtain ⟨k, hk, hx⟩ := mem_genEigenspace.mp hx
  change 1 ⊗ₜ[R] x ∈ genEigenspace (T.baseChange S) (algebraMap R S μ) n
  refine mem_genEigenspace.mpr ⟨k, hk, ?_⟩
  rw [LinearMap.mem_ker] at hx ⊢
  rw [algebraMap_smul, ← LinearMap.baseChange_one, ← LinearMap.baseChange_smul,
    ← LinearMap.baseChange_sub, ← LinearMap.baseChange_pow, LinearMap.baseChange_tmul,
    hx, tmul_zero]

/-- On a sum of primary parts, restriction to one component commutes
with scalar extension if that centre is separated from the others in the
target ring. No tensor injectivity is needed for this image statement. -/
theorem Submodule.baseChange_inf_genEigenspace (S : Type*) [CommRing S] [Algebra R S]
    (n : ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) n) = P) (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (algebraMap R S (a i) - algebraMap R S (a j))) :
    (P ⊓ T.genEigenspace (a j) n).baseChange S =
      P.baseChange S ⊓ genEigenspace (T.baseChange S) (algebraMap R S (a j)) n :=
  (baseChange_gc R M S).l_inf_of_disjoint he
    (B := fun i ↦ genEigenspace (T.baseChange S) (algebraMap R S (a i)) n)
    (fun i ↦ (baseChange_mono S inf_le_right).trans (T.baseChange_genEigenspace_le S (a i) n)) j
    (disjoint_genEigenspace_iSup_of_isUnit_sub (T.baseChange S) n
      (a := fun i ↦ algebraMap R S (a i)) j hu)
