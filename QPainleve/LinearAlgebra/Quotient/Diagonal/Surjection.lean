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
  have := ((finite_ker_gluingDifference_iff p).mp inferInstance).1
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
    have : FiniteDimensional K (ker (LinearMap.pi fun i ↦
        ((P i).comap (ker g).subtype).mkQ)) := by
      by_cases hb : ker g = ⊥
      · have := subsingleton_iff_eq_bot.mpr hb
        infer_instance
      exact (isIndexStable_iff.mp hs _ hb ht hinv).1
    have := finite_ker_pi_mkQ_of_le_range (p := p) (S := Q) h
    exact finiteDimensional_ker₂_of_finiteDimensional_ker₁₃ (exact_subtype_ker_map g)
      (injective_piMap_mapQ_comap P (fun _ ↦ (ker g).subtype))
      (i₁ := LinearMap.pi fun i ↦ ((P i).comap (ker g).subtype).mkQ)
      (i₃ := LinearMap.pi fun i ↦ mkQ ((Q) i))
      (g₂ := LinearMap.piMap fun i ↦ mapQ (P i) ((Q) i) g (le_comap_map _ _)) rfl rfl
  have he := diagonalIndex_ker_add_index_gluingDifference hg h
  have hn := hs.nonpos ht hinv
  omega

end Submodule
