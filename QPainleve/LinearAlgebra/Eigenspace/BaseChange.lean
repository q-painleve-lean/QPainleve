/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Image
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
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
  have hf : (T.baseChange S).comp (mkSemilinear R S) = (mkSemilinear R S).comp T := by
    ext y
    simp
  rw [Submodule.mem_comap]
  change 1 ⊗ₜ[R] x ∈ genEigenspace (T.baseChange S) (algebraMap R S μ) n
  rw [← mkSemilinear_apply]
  exact LinearMap.mapsTo_genEigenspace (mkSemilinear R S) hf μ n hx

/-- On a sum of primary parts, restriction to one component commutes
with scalar extension if that centre is separated from the others in the
target ring. No tensor injectivity is needed for this image statement. -/
theorem Submodule.baseChange_inf_genEigenspace (S : Type*) [CommRing S] [Algebra R S]
    (n : ι → ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) (n i)) = P) (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (algebraMap R S (a i) - algebraMap R S (a j))) :
    (P ⊓ T.genEigenspace (a j) (n j)).baseChange S =
      P.baseChange S ⊓ genEigenspace (T.baseChange S) (algebraMap R S (a j)) (n j) :=
  (baseChange_gc R M S).l_inf_of_disjoint he
    (B := fun i ↦ genEigenspace (T.baseChange S) (algebraMap R S (a i)) (n i))
    (fun i ↦ (baseChange_mono S inf_le_right).trans (T.baseChange_genEigenspace_le S (a i) (n i))) j
    (disjoint_genEigenspace_iSup_of_isUnit_sub (T.baseChange S) n
      (a := fun i ↦ algebraMap R S (a i)) j hu)
