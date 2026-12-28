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
    [AddCommGroup M] [Module R M] {T : Module.End R M} {P : Submodule R M}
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

/-- On a sum of primary parts, restriction to a component commutes
with scalar extension if the differences become units in the target.
This assertion about images needs no tensor injectivity. -/
theorem Submodule.baseChange_inf_maxGenEigenspace (S : Type*) [CommRing S] [Algebra R S]
    (hu : Pairwise fun i j ↦ IsUnit (algebraMap R S (a i) - algebraMap R S (a j)))
    (he : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P) (j : ι) :
    (P ⊓ T.maxGenEigenspace (a j)).baseChange S =
      P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) :=
  (baseChange_gc R M S).l_inf_of_iSupIndep
    (iSupIndep_maxGenEigenspace_of_isUnit_sub (T.baseChange S)
      (a := fun i ↦ algebraMap R S (a i)) hu) he
    (fun i ↦ (baseChange_mono S inf_le_right).trans (T.baseChange_genEigenspace_le S (a i) ⊤)) j
