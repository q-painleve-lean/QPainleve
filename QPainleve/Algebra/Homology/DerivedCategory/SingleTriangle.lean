/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Homology.Ext.Realization

/-! # Realizing triangles with endpoints in the heart by short exact sequences -/

public section

open CategoryTheory CategoryTheory.Pretriangulated

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {D P : C} {G : DerivedCategory C}
    {α : (singleFunctor C 0).obj D ⟶ G} {β : G ⟶ (singleFunctor C 0).obj P}
    {δ : (singleFunctor C 0).obj P ⟶ ((singleFunctor C 0).obj D)⟦(1 : ℤ)⟧}

/-- A distinguished triangle with both endpoints concentrated in degree zero comes from a
short exact sequence. The isomorphism on the middle term intertwines the first two arrows,
and the connecting morphism is the prescribed one. -/
theorem exists_shortExact_of_distTriang_singleFunctor
    (hT : Triangle.mk α β δ ∈ distTriang _) :
    ∃ (M : C) (e : (singleFunctor C 0).obj M ≅ G) (f : D ⟶ M) (g : M ⟶ P)
      (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact),
      (singleFunctor C 0).map f ≫ e.hom = α ∧
      e.hom ≫ β = (singleFunctor C 0).map g ∧ h.singleδ = δ := by
  have := hasExt_of_hasDerivedCategory C
  let a : Abelian.Ext.{w} P D 1 := Abelian.Ext.homEquiv.symm δ
  obtain ⟨M, f, g, w, h, ha⟩ := a.exists_extClass_eq
  have hδ : h.singleδ = δ := by
    rw [← h.extClass_hom, ha]
    exact Abelian.Ext.homEquiv.apply_symm_apply δ
  let φ := isoTriangleOfIso₁₃ h.singleTriangle _ h.singleTriangle_distinguished hT
    (Iso.refl _) (Iso.refl _) (by
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      exact hδ)
  refine ⟨M, Triangle.π₂.mapIso φ, f, g, w, h, ?_, ?_, hδ⟩
  · simpa only [φ, isoTriangleOfIso₁₃_hom_hom₁, Iso.refl_hom, Category.id_comp] using!
      φ.hom.comm₁
  · simpa only [φ, isoTriangleOfIso₁₃_hom_hom₃, Iso.refl_hom, Category.comp_id] using!
      φ.hom.comm₂.symm

end DerivedCategory
