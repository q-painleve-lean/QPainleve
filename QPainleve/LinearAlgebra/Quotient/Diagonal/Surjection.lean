/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-!
# Index bounds on quotients of stable families

A surjection with proper invariant kernel induces the image steps on its
target. Enlarging those steps and allowing noninjective local maps both
increase the index. The index set need not be finite.
-/

public section

open LinearMap Module Function

namespace Submodule

variable {ι Λ K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] {A : Λ → End K W} {P : ι → Submodule K W}
    {g : W →ₗ[K] V} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {p : ∀ i, M i →ₗ[K] V}

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "Q" => (fun i ↦ map g (P i))
local notation "R" => (fun i ↦ LinearMap.range (p i))

/-- A family contained in the local images has finite intersection as soon
as the space of compatible lifts is finite-dimensional. -/
theorem finiteDimensional_ker_pi_mkQ_of_le_range {S : ι → Submodule K V}
    (h : S ≤ R) [FiniteDimensional K (ker (gluingDifference p))] :
    FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (S i))) := by
  have hr := Module.Finite.of_surjective _ (surjective_gluingProjection p)
  apply Submodule.finiteDimensional_of_le (show _ ≤
    ker (LinearMap.pi fun i ↦ mkQ ((R) i)) from ?_)
  rw [← Subquotient.piMap_factor_comp_pi_mkQ _ _ h]
  exact ker_le_ker_comp _ _

/-- The diagonal index decomposes as the index on the kernel plus the gluing
index on the target, less the two defects at the local spaces. -/
theorem diagonalIndex_ker_add_index_gluingDifference
    (hg : Surjective g) (h : Q ≤ R)
    [FiniteDimensional K ((∀ i, W ⧸ P i) ⧸ LinearMap.range D)]
    [FiniteDimensional K (ker (gluingDifference p))]
    [FiniteDimensional K (ker D)] :
    diagonalIndex P (ker g) + (gluingDifference p).index =
      (D).index + finrank K (∀ i, ((R) i).Subquotient ((Q) i)) +
        finrank K (∀ i, ker (p i)) := by
  have he : Exact (ker g).subtype g := by rw [LinearMap.exact_iff, range_subtype]
  have hr := Module.Finite.of_surjective _ (surjective_gluingProjection p)
  have := finiteDimensional_ker_pi_mkQ_of_le_range h
  obtain ⟨hl, hc, hq⟩ := finite_pi_mkQ_of_exact P he (ker g).injective_subtype hg
  rw [diagonalIndex_def, index_gluingDifference_eq_add_finrank_ker,
    index_pi_mkQ_of_exact P he (ker g).injective_subtype hg,
    Subquotient.index_pi_mkQ_eq_add_finrank h, add_assoc, add_assoc, add_assoc]

/-- Every nonzero quotient with invariant kernel and compatible local maps
has gluing index at least the original diagonal index. -/
theorem IsIndexStable.index_le_index_gluingDifference_of_surjective
    (hs : IsIndexStable A P) (hg : Surjective g) (ht : ker g ≠ ⊤)
    (hinv : ∀ l, ker g ∈ (A l).invtSubmodule) (h : Q ≤ R)
    [FiniteDimensional K ((∀ i, W ⧸ P i) ⧸ LinearMap.range D)]
    [FiniteDimensional K (ker (gluingDifference p))]
    [FiniteDimensional K (ker D)] :
    (D).index ≤ (gluingDifference p).index := by
  have he := diagonalIndex_ker_add_index_gluingDifference hg h
  have hn := hs.nonpos ht hinv
  omega

end Submodule
