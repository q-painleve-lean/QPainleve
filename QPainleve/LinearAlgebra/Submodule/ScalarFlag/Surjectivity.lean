/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Submodule.Flag.Surjectivity
import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Basic
import Mathlib.RingTheory.Flat.LocallyFree

/-! # Surjectivity down a flag with finite successive quotients -/

public section

open scoped TensorProduct

namespace Submodule

private theorem injective_of_surjective_comp {R X Y Z : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [Module.Finite R X] [Module.Flat R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [Module.Finite R Z] [Module.Flat R Z] {π : X →ₗ[R] Y} {φ : Y →ₗ[R] Z}
    (hπ : Function.Surjective π) (hs : Function.Surjective φ)
    (hr : ∀ m : PrimeSpectrum R, Module.rankAtStalk X m = Module.rankAtStalk Z m) :
    Function.Injective φ :=
  Function.Injective.of_comp_right (g := π)
    (Module.bijective_of_surjective_of_rankAtStalk_eq (φ := φ ∘ₗ π)
      (hs.comp hπ) fun _ _ ↦ hr _).1 hπ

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
  exact injective_of_surjective_comp (π := LinearMap.id) Function.surjective_id hs
    fun _ ↦ (h.rank i _).trans (g.rank i _).symm

/-- After base change the source grades need only be quotients of the extended grades.
Surjectivity at the last stage still descends, without a flatness assumption. -/
theorem IsScalarFlag.map_baseChange_eq_of_map_last {R M S N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [CommRing S] [Algebra R S] [AddCommGroup N] [Module S N]
    {n : ℕ} {T : Module.End R M} {U : Module.End S N} {c : Fin n → R} {c' : Fin n → S}
    {d : Fin n → ℕ} {Q P : Submodule R M} {Q' P' : Submodule S N}
    {C : Fin (n + 1) → Submodule R M} {D : Fin (n + 1) → Submodule S N}
    (h : IsScalarFlag T c d Q P C) (g : IsScalarFlag U c' d Q' P' D)
    {f : S ⊗[R] M →ₗ[S] N} (hf : ∀ i, ((C i).baseChange S).map f ≤ D i)
    (hp : (P.baseChange S).map f = P') (j : Fin (n + 1)) :
    ((C j).baseChange S).map f = D j := by
  refine Submodule.map_eq_of_map_last g.monotone hf (by rwa [h.last, g.last]) ?_ j
  intro i φ hs
  have := h.finite i
  have := h.projective i
  have := g.finite i
  have := g.projective i
  refine injective_of_surjective_comp
    (Subquotient.baseChangeMap_surjective S (C i.succ) (C i.castSucc)) hs fun m ↦ ?_
  rw [Module.rankAtStalk_baseChange]
  exact (h.rank i _).trans (g.rank i _).symm

/-- Surjectivity at the top and invariance at the bottom imply
surjectivity at every stage, even for nonunit scalar values. -/
theorem IsScalarFlag.map_eq_self_of_map_last {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {Q P : Submodule R M} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) (hQ : Q ≤ Q.comap T) (hP : P.map T = P)
    (j : Fin (n + 1)) : (F j).map T = F j :=
  H.map_eq_of_map_last H (fun i ↦ map_le_iff_le_comap.mpr (H.invariant hQ i)) hP j

end Submodule
