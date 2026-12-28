/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant

/-! # Invariant submodules of a direct sum of distinct eigenlines -/

public section

open Module Finsupp Set

namespace Submodule

variable {ι J R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A : ι → Module.End R (J →₀ V)} {c : J → ι → R}

/-- An invariant submodule contains every nonzero coordinate component of
each of its vectors, provided the characters are pairwise separated by
unit differences. The coefficient module and the index sets are arbitrary. -/
theorem single_mem_of_invariant (P : Submodule R (J →₀ V))
    (hA : ∀ l j v, A l (single j v) = c j l • single j v)
    (hc : Pairwise fun i j ↦ ∃ l, IsUnit (c i l - c j l))
    (hp : ∀ l, MapsTo (A l) P P) {x : J →₀ V} (hx : x ∈ P) (j : J) :
    single j (x j) ∈ P := by
  by_cases hj : j ∈ x.support
  · exact P.mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub hp (g := c)
      (v := fun i ↦ single i (x i)) (fun _ _ _ _ hij ↦ hc hij)
      (fun i _ ↦ (mem_iInf _).mpr fun l ↦
        Module.End.mem_eigenspace_iff.mpr (hA l i (x i)))
      (by change x.sum single ∈ P; rwa [sum_single]) hj
  · rw [notMem_support_iff.mp hj, single_zero]
    exact P.zero_mem

variable {K : Type*} [Field K]

/-- Every invariant subspace of a diagonal operator with distinct eigenvalues
is the full space of functions supported on its set of eigenlines. -/
theorem eq_supported_of_diagonal (P : Submodule K (J →₀ K))
    {X : Module.End K (J →₀ K)} {u : J → K} (hu : Function.Injective u)
    (hX : ∀ j, X (single j 1) = u j • single j 1) (hp : MapsTo X P P) :
    P = supported K K {j | single j 1 ∈ P} := by
  refine le_antisymm (fun x hx ↦ (mem_supported K x).mpr ?_) ?_
  · intro j hj
    have h := P.single_mem_of_invariant (A := fun _ : Unit ↦ X) (c := fun i _ ↦ u i)
      (fun _ i v ↦ by
        have he := congrArg (v • ·) (hX i)
        rw [← map_smul] at he
        simpa [smul_single, mul_comm] using he)
      (fun _ _ h ↦ ⟨(), isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hu.ne h))⟩) (fun _ ↦ hp) hx j
    have hne := mem_support_iff.mp (show j ∈ x.support from hj)
    simpa [smul_single, hne] using P.smul_mem (x j)⁻¹ h
  · rw [supported_eq_span_single, span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi

/-- A nonzero invariant subspace contains a coordinate line. -/
theorem exists_single_mem_of_diagonal {P : Submodule K (J →₀ K)}
    {X : Module.End K (J →₀ K)} {u : J → K} (hu : Function.Injective u)
    (hX : ∀ j, X (single j 1) = u j • single j 1) (hx : MapsTo X P P) (hne : P ≠ ⊥) :
    ∃ j, single j 1 ∈ P := by
  by_contra! h
  have he : {j | single j 1 ∈ P} = ∅ := Set.eq_empty_of_forall_notMem h
  exact hne ((P.eq_supported_of_diagonal hu hX hx).trans (by rw [he, supported_empty]))

end Submodule
