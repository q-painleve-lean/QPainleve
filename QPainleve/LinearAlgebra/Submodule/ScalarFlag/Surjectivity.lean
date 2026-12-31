/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import Mathlib.RingTheory.Flat.LocallyFree

/-! # Surjectivity down a flag with finite successive quotients -/

public section

namespace Submodule

/-- Surjectivity descends from the last stage when the target chain is
increasing and surjections between corresponding grades are injective. -/
theorem map_eq_of_map_last {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} {C : Fin (n + 1) → Submodule R M}
    {D : Fin (n + 1) → Submodule R N} {f : M →ₗ[R] N} (hm : Monotone D)
    (hf : ∀ i, (C i).map f ≤ D i) (hp : (C (Fin.last n)).map f = D (Fin.last n))
    (hinj : ∀ (i : Fin n) (φ : (C i.succ).Subquotient (C i.castSucc) →ₗ[R]
      (D i.succ).Subquotient (D i.castSucc)), Function.Surjective φ → Function.Injective φ)
    (j : Fin (n + 1)) : (C j).map f = D j := by
  induction j using Fin.reverseInduction with
  | last => exact hp
  | cast i ih =>
    exact map_eq_of_injective_of_surjective_subquotient (hinj i)
      (map_le_iff_le_comap.mp (hf _)) ih (hm (Fin.castSucc_le_succ i))

/-- For flags of the same successive ranks, a map respecting each stage
and surjective at the top is surjective at every stage. -/
theorem IsScalarFlag.map_eq_of_map_last {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} {T : Module.End R M} {U : Module.End R N}
    {c c' : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M} {Q' P' : Submodule R N}
    {C : Fin (n + 1) → Submodule R M} {D : Fin (n + 1) → Submodule R N}
    (h : IsScalarFlag T c d Q P C) (g : IsScalarFlag U c' d Q' P' D) {f : M →ₗ[R] N}
    (hf : ∀ i, (C i).map f ≤ D i) (hp : P.map f = P') (j : Fin (n + 1)) :
    (C j).map f = D j := by
  refine Submodule.map_eq_of_map_last g.monotone hf (by rwa [h.last, g.last]) ?_ j
  intro i φ hs
  have := h.finite i
  have := g.finite i
  have := h.projective i
  have := g.projective i
  exact (Module.bijective_of_surjective_of_rankAtStalk_eq hs
    fun _ _ ↦ (h.rank i _).trans (g.rank i _).symm).1

/-- Surjectivity at the top and invariance at the bottom imply
surjectivity at every stage, even for nonunit scalar values. -/
theorem IsScalarFlag.map_eq_self_of_map_last {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {Q P : Submodule R M} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) (hQ : Q ≤ Q.comap T) (hP : P.map T = P)
    (j : Fin (n + 1)) : (F j).map T = F j :=
  H.map_eq_of_map_last H (fun i ↦ map_le_iff_le_comap.mpr (H.invariant hQ i)) hP j

end Submodule
