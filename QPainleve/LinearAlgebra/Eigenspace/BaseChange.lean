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

/-- On a sum of primary parts with pairwise unit differences, taking
the specified part commutes with arbitrary scalar extension. This
assertion about images needs no tensor injectivity. -/
theorem Submodule.baseChange_inf_maxGenEigenspace (S : Type*) [CommRing S] [Algebra R S]
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j))
    (he : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P) (j : ι) :
    (P ⊓ T.maxGenEigenspace (a j)).baseChange S =
      P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) := by
  have hi : Pairwise fun i j ↦ IsUnit (algebraMap R S (a i) - algebraMap R S (a j)) := by
    intro i j h
    rw [← map_sub]
    exact (hu h).map _
  exact (baseChange_gc R M S).l_inf_of_iSupIndep
    (iSupIndep_maxGenEigenspace_of_isUnit_sub (T.baseChange S)
      (a := fun i ↦ algebraMap R S (a i)) hi) he
    (fun i ↦ T.baseChange_genEigenspace_le S _ ⊤) j
