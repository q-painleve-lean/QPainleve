/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Scalar multiples detected by evaluation

A space of morphisms can be tested at a single nonzero finite-dimensional
fibre. Over an algebraically closed field, if each nonzero morphism evaluates
to an injection, any morphism evaluating to an isomorphism spans the space.
-/

public section

namespace LinearMap

variable {K V E F : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Nontrivial E]
  [AddCommGroup F] [Module K F] (ev : V →ₗ[K] (E →ₗ[K] F))

/-- If `x` evaluates to a bijection, it suffices to test injectivity on
the nonzero differences `y - c • x` to conclude that `y` is a unique
scalar multiple of `x`. -/
theorem existsUnique_eq_smul_of_bijective_apply_of_injective_apply
    {x : V} (hx : Function.Bijective (ev x)) (y : V)
    (h : ∀ c : K, y - c • x ≠ 0 → Function.Injective (ev (y - c • x))) :
    ∃! c : K, y = c • x := by
  let e := LinearEquiv.ofBijective (ev x) hx
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp (ev y))
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have he : ev y v = c • ev x v := by
    have := e.symm_apply_eq.mp (show e.symm (ev y v) = c • v from hv.apply_eq_smul)
    rw [map_smul] at this
    exact this
  have hy : y = c • x := by
    by_contra hne
    apply hv.2
    apply h c (sub_ne_zero.mpr hne)
    rw [map_zero, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he, sub_self]
  have hx' : x ≠ 0 := fun hzero ↦ ne_zero_of_injective hx.1 (by rw [hzero, map_zero])
  exact ⟨c, hy, fun _ h' ↦ smul_left_injective K hx' (h'.symm.trans hy)⟩

/-- Linear evaluation taking every nonzero vector to a bijection bounds the
rank of the parameter space, even when no nonzero vector is given. -/
theorem rank_le_one_of_bijective_apply
    (h : ∀ z, z ≠ 0 → Function.Bijective (ev z)) : Module.rank K V ≤ 1 := by
  rw [rank_le_one_iff]
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  refine ⟨x, fun y ↦ ?_⟩
  obtain ⟨c, hc, _⟩ :=
    ev.existsUnique_eq_smul_of_bijective_apply_of_injective_apply (h x hx) y
      (fun c hc ↦ (h _ hc).1)
  exact ⟨c, hc.symm⟩

end LinearMap
