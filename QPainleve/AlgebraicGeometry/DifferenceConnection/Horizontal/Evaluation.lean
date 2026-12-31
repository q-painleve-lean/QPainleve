/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Horizontal.Basic

/-! # Evaluation of linear systems of regular horizontal maps

The comparison with bundle maps only has to be injective. For example, the
equations can impose further local conditions. The functor to types can
evaluate at a point or on sections. It need not reflect isomorphisms.
-/

public section

open CategoryTheory Module Function
open scoped AlgebraicGeometry

universe u w

namespace LinearMap

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {k : Type u} [Field k]
    {M N V W : Type*} [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (d : M →ₗ[k] N) (b : M →ₗ[k] V →ₗ[k] W)

/-- The kernel embeds linearly in the regular horizontal maps between
connections satisfying the invariant degree bounds. Under the given
identifications, the action of a solution is the image of its bundle map
under a functor. Only the kernel, not the ambient space, is compared. -/
inductive HasHorizontalEvaluation : Prop where
  /-- Exhibit the connections, the faithful comparison and the evaluation. -/
  | mk {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
      (E F : RationalDifferenceConnection σ)
      [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
      [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)
      (hE : E.HasNonpositiveInvariantDegrees k hX)
      (hF : F.HasNonpositiveInvariantDegrees k hX)
      (hr : E.bundle.rank (genericPoint X) ≤ F.bundle.rank (genericPoint X))
      (hd : 0 < degree k E.bundle) (hle : degree k F.bundle ≤ degree k E.bundle)
      (e : ker d →ₗ[k] (E.bundle.obj ⟶ F.bundle.obj)) (he : Injective e)
      (hs : ∀ t, ∃ g : E ⟶ F, g.hom.hom.hom = e t)
      (D : X.Modules ⥤ Type w) (i : V ≃ D.obj E.bundle.obj) (j : W ≃ D.obj F.bundle.obj)
      (hb : ∀ (t : ker d) v, j (b t v) = D.map (e t) (i v))

namespace HasHorizontalEvaluation

open TauCeti.AlgebraicGeometry.RationalDifferenceConnection

variable {d b}

/-- Over algebraically closed constants the solution space has rank at most one. -/
theorem rank_ker_le_one [IsAlgClosed k] (h : d.HasHorizontalEvaluation b) :
    Module.rank k (ker d) ≤ 1 := by
  cases h with
  | mk E F hX hE hF hr hd hle e he hs D i j hb =>
    have ho := rank_le_one_of_horizontal k hX hE hF hr hd hle e.range (by
      rintro _ ⟨x, rfl⟩
      exact hs x)
    have hrank := (LinearEquiv.ofInjective e he).lift_rank_eq
    simpa only [Cardinal.lift_le_one_iff] using hrank.le.trans
      (Cardinal.lift_le_one_iff.mpr ho)

/-- The dimension test for geometric kernels, without a separate
finite-dimensionality assumption. -/
theorem finrank_ker_le_one [IsAlgClosed k] (h : d.HasHorizontalEvaluation b) :
    finrank k (ker d) ≤ 1 :=
  Module.finrank_le_of_rank_le (by simpa using h.rank_ker_le_one)

/-- Every nonzero solution acts bijectively, even if the constants are
not algebraically closed. -/
theorem bijective_of_ne_zero (h : d.HasHorizontalEvaluation b)
    {t : M} (ht : t ∈ ker d) (hne : t ≠ 0) : Bijective (b t) := by
  cases h with
  | @mk X _ σ E F _ _ _ _ hX hE hF hr hd hle e he hs D i j hb =>
    let x : ker d := ⟨t, ht⟩
    obtain ⟨g, hg⟩ := hs x
    let U := forgetBundle σ ⋙ ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree _)
    have hn : e x ≠ 0 := (map_ne_zero_iff e he).mpr fun hz ↦ hne (congrArg Subtype.val hz)
    have h' : Bijective (D.map (e x)) := by
      rw [← hg] at hn ⊢
      have := isIso_map_of_ne_zero k hX hE hF hr hd hle g hn
      exact ConcreteCategory.bijective_of_isIso (D.map (U.map g))
    have hj : j ∘ (b t) = D.map (e x) ∘ i := funext (hb x)
    rw [← Equiv.comp_bijective _ j, hj, i.bijective_comp]
    exact h'

/-- Imposing further linear conditions preserves the comparison. -/
theorem mono {N' : Type*} [AddCommMonoid N'] [Module k N'] {d' : M →ₗ[k] N'}
    (h : d.HasHorizontalEvaluation.{u, w} b) (hker : ker d' ≤ ker d) :
    d'.HasHorizontalEvaluation.{u, w} b := by
  cases h with
  | mk E F hX hE hF hr hd hle e he hs D i j hb =>
    let ι := Submodule.inclusion hker
    exact .mk E F hX hE hF hr hd hle (e.comp ι) (he.comp (Submodule.inclusion_injective hker))
      (fun t ↦ hs (ι t)) D i j (fun t ↦ hb (ι t))

end HasHorizontalEvaluation

end LinearMap
