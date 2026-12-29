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
  have hr := Module.Finite.of_surjective _ (surjective_gluingProjection p)
  rw [index_gluingDifference_eq_add_finrank_ker, ← add_assoc,
    diagonalIndex_ker_add_of_surjective P (R) g h hg]

/-- Every nonzero quotient with invariant kernel and compatible local maps
has gluing index at least the original diagonal index. -/
theorem IsIndexStable.index_le_index_gluingDifference_of_surjective
    (hs : IsIndexStable A P) (hg : Surjective g) (ht : ker g ≠ ⊤)
    (hinv : ∀ l, ker g ∈ (A l).invtSubmodule) (h : Q ≤ R)
    [FiniteDimensional K ((∀ i, W ⧸ P i) ⧸ LinearMap.range D)]
    [FiniteDimensional K (ker (gluingDifference p))] :
    (D).index ≤ (gluingDifference p).index := by
  have : FiniteDimensional K (ker D) := by
    refine Module.Finite.iff_fg.mpr (fg_of_fg_map_of_fg_inf_ker g ?_ ?_)
    · have := finite_ker_pi_mkQ_of_le_range (p := p) (S := Q) h
      have hle : (ker D).map g ≤ ker (LinearMap.pi fun i ↦ mkQ ((Q) i)) := by
        simp only [ker_pi, ker_mkQ]
        exact le_iInf fun i ↦ map_mono (iInf_le P i)
      have := isNoetherian_of_le hle
      exact Module.Finite.iff_fg.mp (IsNoetherian.finite _ _)
    · by_cases hb : ker g = ⊥
      · rw [hb, inf_bot_eq]
        exact fg_bot
      have hfin := (isIndexStable_iff.mp hs _ hb ht hinv).1
      rw [inf_comm, ← map_comap_subtype]
      apply Submodule.FG.map
      simpa only [ker_pi, ker_mkQ, comap_iInf] using Module.Finite.iff_fg.mp hfin
  have he := diagonalIndex_ker_add_index_gluingDifference hg h
  have hn := hs.nonpos ht hinv
  omega

end Submodule
