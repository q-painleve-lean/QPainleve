/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Image
import QPainleve.LinearAlgebra.TensorProduct.Semilinear

/-! # Base change of split primary components -/

public section

open Module.End Submodule

variable {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} (P : Submodule R M)
    {a : ι → R}

/-- The image of a generalized eigenspace under any scalar extension
is contained in the corresponding generalized eigenspace. -/
theorem Module.End.baseChange_genEigenspace_le (S : Type*) [CommRing S] [Algebra R S]
    (T : Module.End R M) (μ : R) (n : ℕ∞) :
    (T.genEigenspace μ n).baseChange S ≤
      genEigenspace (T.baseChange S) (algebraMap R S μ) n := by
  rw [Submodule.baseChange_eq_span_image_mkSemilinear, Submodule.span_le, Set.image_subset_iff]
  exact LinearMap.mapsTo_genEigenspace _ (T.baseChange_comp_mkSemilinear S) μ n

/-- On a sum of primary parts, restriction to one component commutes
with scalar extension if that centre is separated from the others in the
target ring. No tensor injectivity is needed for this image statement. -/
theorem Submodule.baseChange_inf_genEigenspace (S : Type*) [CommRing S] [Algebra R S]
    (n : ι → ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) (n i)) = P) (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (algebraMap R S (a i) - algebraMap R S (a j))) :
    (P ⊓ T.genEigenspace (a j) (n j)).baseChange S =
      P.baseChange S ⊓ genEigenspace (T.baseChange S) (algebraMap R S (a j)) (n j) := by
  rw [baseChange_eq_span_image_mkSemilinear, baseChange_eq_span_image_mkSemilinear]
  exact P.span_image_inf_genEigenspace n he (T.baseChange_comp_mkSemilinear S) j hu

/-- If a submodule splits into maximal generalized eigenspaces, the component at a
centre separated over the source ring commutes with arbitrary scalar extension. -/
theorem Submodule.baseChange_inf_maxGenEigenspace_of_split (S : Type*) [CommRing S] [Algebra R S]
    (he : (⨆ i, P ⊓ T.maxGenEigenspace (a i)) = P) (j : ι)
    (hu : ∀ i, i ≠ j → IsUnit (a i - a j)) :
    (P ⊓ T.maxGenEigenspace (a j)).baseChange S =
      P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) :=
  P.baseChange_inf_genEigenspace S (fun _ ↦ ⊤) he j fun i hi ↦ by
    rw [← map_sub]
    exact (hu i hi).map _
