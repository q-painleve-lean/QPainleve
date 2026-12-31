/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Vanishing
public import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Detecting isomorphisms of vector bundles on fibers

Pullback to a jointly surjective family detects surjectivity of a map
to a vector bundle. For maps between bundles of equal rank, this tests
invertibility as well. In particular one can test on the scheme-theoretic
fibers of any morphism, without imposing reducedness on its target.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

variable {E F : FiniteLocallyFreeSheaf X}

/-- For maps of vector bundles, it suffices to test invertibility after
pullbacks whose images contain a specialization of each point. -/
theorem Hom.isIso_iff_forall_isIso_pullback_of_specializes (φ : E.obj ⟶ F.obj)
    {ι : Type*} {Y : ι → Scheme.{u}} (p : ∀ i, Y i ⟶ X)
    (hp : ∀ x : X, ∃ i, ∃ y : Y i, x ⤳ p i y) :
    IsIso φ ↔ ∀ i, IsIso ((pullback (p i)).map φ) := by
  refine ⟨fun _ i ↦ by infer_instance, fun h ↦ ?_⟩
  have : Epi φ := φ.epi_of_forall_epi_pullback_of_specializes p hp fun i ↦ by
    have := h i
    infer_instance
  apply Hom.isIso_of_epi_of_rank_le φ
  intro x
  obtain ⟨i, y, hy⟩ := hp x
  rw [(hy.map E.rank.continuous).eq, (hy.map F.rank.continuous).eq]
  have := h i
  have he := isFiniteLocallyFree_pullback (p i) E.property
  have hf := isFiniteLocallyFree_pullback (p i) F.property
  rw [← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply _ E he,
    ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply _ F hf]
  exact (DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
    (E := ⟨_, he⟩) (F := ⟨_, hf⟩) (asIso ((pullback (p i)).map φ))) y).le

/-- Isomorphisms of vector bundles can be tested after any jointly surjective
family of pullbacks. The component ranks need not be prescribed. -/
theorem Hom.isIso_iff_forall_isIso_pullback_of_jointlySurjective (φ : E.obj ⟶ F.obj)
    {ι : Type*} {Y : ι → Scheme.{u}} (p : ∀ i, Y i ⟶ X)
    (hp : ∀ x : X, ∃ i, ∃ y : Y i, p i y = x) :
    IsIso φ ↔ ∀ i, IsIso ((pullback (p i)).map φ) := by
  refine Hom.isIso_iff_forall_isIso_pullback_of_specializes φ p fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := hp x
  exact ⟨i, y, specializes_refl _⟩

/-- Fiberwise invertibility detects isomorphisms of finite locally free sheaves.
Scheme-theoretic fibers suffice, even for a nonreduced base. -/
theorem Hom.isIso_iff_forall_isIso_pullback_fiberι (φ : E.obj ⟶ F.obj) (f : X ⟶ S) :
    IsIso φ ↔ ∀ s : S, IsIso ((pullback (f.fiberι s)).map φ) :=
  Hom.isIso_iff_forall_isIso_pullback_of_jointlySurjective φ f.fiberι
    fun x ↦ ⟨f x, f.asFiber x, f.fiberι_asFiber x⟩

end AlgebraicGeometry.Scheme.Modules
