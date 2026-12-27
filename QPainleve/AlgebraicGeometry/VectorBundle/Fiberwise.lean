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

/-- Isomorphisms of vector bundles can be tested after any jointly surjective
family of pullbacks. The component ranks need not be prescribed. -/
theorem Hom.isIso_iff_forall_isIso_pullback_of_jointlySurjective (φ : E.obj ⟶ F.obj)
    {ι : Type*} {Y : ι → Scheme.{u}} (p : ∀ i, Y i ⟶ X)
    (hp : ∀ x : X, ∃ i, ∃ y : Y i, p i y = x) :
    IsIso φ ↔ ∀ i, IsIso ((pullback (p i)).map φ) := by
  refine ⟨fun _ i ↦ by infer_instance, fun h ↦ ?_⟩
  have := φ.epi_of_forall_epi_pullback_of_jointlySurjective p hp fun i ↦ by
    have := h i
    infer_instance
  apply Hom.isIso_of_epi_of_rank_le φ
  intro x
  obtain ⟨i, y, rfl⟩ := hp x
  have := h i
  have he := isFiniteLocallyFree_pullback (p i) E.property
  have hf := isFiniteLocallyFree_pullback (p i) F.property
  rw [← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply _ E he,
    ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply _ F hf]
  exact Hom.rank_le_of_epi (E := ⟨_, hf⟩) (F := ⟨_, he⟩) (inv ((pullback (p i)).map φ)) y

/-- Scheme-theoretic fibers cover their source, even without any
flatness or surjectivity assumption on the structure map. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.jointlySurjective_fiberι (f : X ⟶ S) :
    ∀ x : X, ∃ s, ∃ y : f.fiber s, f.fiberι s y = x := by
  intro x
  refine ⟨f x, ?_⟩
  change x ∈ Set.range (f.fiberι (f x))
  rw [Scheme.Hom.range_fiberι]
  exact rfl

/-- Fiberwise invertibility detects isomorphisms of finite locally free sheaves.
Scheme-theoretic fibers suffice, even for a nonreduced base. -/
theorem Hom.isIso_iff_forall_isIso_pullback_fiberι (φ : E.obj ⟶ F.obj) (f : X ⟶ S) :
    IsIso φ ↔ ∀ s : S, IsIso ((pullback (f.fiberι s)).map φ) :=
  Hom.isIso_iff_forall_isIso_pullback_of_jointlySurjective φ _ f.jointlySurjective_fiberι

end AlgebraicGeometry.Scheme.Modules
