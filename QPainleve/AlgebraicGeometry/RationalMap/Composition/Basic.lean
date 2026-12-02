/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import QPainleve.AlgebraicGeometry.RationalMap.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Postcomposition of partial and rational maps

Postcomposition with a monomorphism of schemes is injective on both partial maps
and rational maps. Postcomposition can enlarge the domain of definition. On a
reduced source, the kernel of the postcomposing morphism is contained in the
kernel of every representative of the composite. Postcomposition by a morphism
commutes with precomposition by a dominant rational map.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

namespace Hom

/-- Postcomposing the rational map of a morphism gives the rational map of the composite. -/
@[simp]
theorem toRationalMap_compHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.toRationalMap.compHom g = (f ≫ g).toRationalMap := by
  simp only [Hom.toRationalMap, ← RationalMap.compHom_toRationalMap, Hom.toPartialMap_compHom]

/-- A morphism from a reduced scheme to a separated scheme is determined by its rational map. -/
theorem toRationalMap_injective [IsReduced X] [Y.IsSeparated] :
    Function.Injective (fun f : X ⟶ Y ↦ f.toRationalMap) := by
  intro f g h
  have he := (PartialMap.equiv_toPartialMap_iff_of_isSeparated (terminal.from X) (terminal.from Y)
    (f := f.toPartialMap) (g := g) (by simp)).mp (PartialMap.toRationalMap_eq_iff.mp h)
  -- Both partial maps have domain `⊤`, whose inclusion is `X.topIso.hom`.
  exact (cancel_epi X.topIso.hom).mp he

/-- Postcomposition by a monomorphism is injective on partial maps. -/
theorem partialMap_compHom_injective (i : Y ⟶ Z) [Mono i] :
    Function.Injective (fun p : X.PartialMap Y ↦ p.compHom i) := by
  intro p q e
  obtain ⟨h, hh⟩ := (PartialMap.ext_iff _ _).mp e
  have hh' : p.hom ≫ i = (X.isoOfEq h).hom ≫ q.hom ≫ i := hh
  exact PartialMap.ext p q h ((cancel_mono i).mp
    (hh'.trans (Category.assoc _ _ _).symm))

/-- Postcomposition by a monomorphism is injective on rational maps. -/
theorem rationalMap_compHom_injective (i : Y ⟶ Z) [Mono i] :
    Function.Injective (fun f : X ⤏ Y ↦ f.compHom i) := by
  intro f g he
  obtain ⟨p, rfl⟩ := f.exists_rep
  obtain ⟨q, rfl⟩ := g.exists_rep
  dsimp only at he
  rw [← RationalMap.compHom_toRationalMap, ← RationalMap.compHom_toRationalMap] at he
  obtain ⟨W, hW, hWp, hWq, e⟩ := PartialMap.toRationalMap_eq_iff.mp he
  apply PartialMap.toRationalMap_eq_iff.mpr
  refine ⟨W, hW, hWp, hWq, ?_⟩
  apply (cancel_mono i).mp
  have h : X.homOfLE hWp ≫ p.hom ≫ i = X.homOfLE hWq ≫ q.hom ≫ i := e
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

end Hom

namespace RationalMap

/-- Postcomposing with the identity morphism preserves a rational map. -/
@[simp]
theorem compHom_id (f : X ⤏ Y) : f.compHom (𝟙 Y) = f := by
  obtain ⟨p, rfl⟩ := f.exists_rep
  rw [← compHom_toRationalMap, PartialMap.compHom_id]

/-- Postcomposition by a morphism commutes with precomposition by a dominant rational map.
The middle rational map can have nondense image. -/
theorem comp_compHom {W : Scheme.{u}} [PreirreducibleSpace W] [Nonempty X]
    (a : W ⤏ X) [a.IsDominant] (f : X ⤏ Y) (i : Y ⟶ Z) :
    a.comp (f.compHom i) = (a.comp f).compHom i := by
  obtain ⟨p, rfl⟩ := f.exists_rep
  rw [← compHom_toRationalMap, comp_def, comp_def, ← compHom_toRationalMap]
  apply congrArg PartialMap.toRationalMap
  simp only [PartialMap.comp, PartialMap.compHom, Category.assoc]

/-- Transport a rational map along isomorphisms of its source and target. -/
noncomputable def isoCongr {X' Y' : Scheme} [Nonempty X] [PreirreducibleSpace X']
    (f : X ⤏ Y) (e : X ≅ X') (d : Y ≅ Y') : X' ⤏ Y' :=
  (e.inv.toRationalMap.comp f).compHom d.hom

instance {X' Y' : Scheme} [Nonempty X] [Nonempty Y] [PreirreducibleSpace X']
    (f : X ⤏ Y) [f.IsDominant] (e : X ≅ X') (d : Y ≅ Y') :
    (f.isoCongr e d).IsDominant := by
  rw [isoCongr, ← comp_toRationalMap]
  infer_instance

/-- A morphism resolves a transported rational map exactly when its source projection and
the proposed resolution, expressed on the original schemes, resolve the original map. -/
theorem comp_isoCongr_eq_toRationalMap_iff {X' Y' W : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace X'] [PreirreducibleSpace W]
    (f : X ⤏ Y) (e : X ≅ X') (d : Y ≅ Y') (p : W ⟶ X') [IsDominant p] (r : W ⟶ Y') :
    p.toRationalMap.comp (f.isoCongr e d) = r.toRationalMap ↔
      (p ≫ e.inv).toRationalMap.comp f = (r ≫ d.inv).toRationalMap := by
  simp only [isoCongr, comp_compHom, ← comp_assoc, comp_toRationalMap, Hom.toRationalMap_compHom]
  constructor
  · intro h
    apply d.hom.rationalMap_compHom_injective
    simpa only [Hom.toRationalMap_compHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      using h
  · intro h
    rw [h, Hom.toRationalMap_compHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (f : X ⤏ Y) (i : Y ⟶ Z)

/-- Postcomposition by a morphism is defined at every point where the rational map is defined. -/
theorem domain_le_domain_compHom : f.domain ≤ (f.compHom i).domain := by
  intro x hx
  obtain ⟨q, hxq, hq⟩ := mem_domain.mp hx
  have hr := (compHom_toRationalMap q i).trans (congrArg (·.compHom i) hq)
  exact mem_domain.mpr ⟨q.compHom i, hxq, hr⟩

variable [IsReduced X]

/-- Every representative of the postcomposition annihilates the kernel of the
postcomposing morphism on its entire domain. -/
theorem ker_le_of_toRationalMap_eq_compHom (r : X.PartialMap Z)
    (hr : r.toRationalMap = f.compHom i) : i.ker ≤ r.hom.ker := by
  obtain ⟨p, hp⟩ := f.exists_rep
  have hr' : r.toRationalMap = (p.compHom i).toRationalMap := by
    rw [compHom_toRationalMap, hp]
    exact hr
  obtain ⟨W, hW, hWr, hWp, e⟩ := PartialMap.toRationalMap_eq_iff.mp hr'
  have he : X.homOfLE hWr ≫ r.hom = X.homOfLE hWp ≫ p.hom ≫ i := e
  have : IsDominant (X.homOfLE hWr) := Opens.isDominant_homOfLE hW hWr
  have : IsSchemeTheoreticallyDominant (X.homOfLE hWr) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  calc
    i.ker ≤ ((X.homOfLE hWp ≫ p.hom) ≫ i).ker := Hom.le_ker_comp _ _
    _ = (X.homOfLE hWr ≫ r.hom).ker := congrArg Hom.ker
      ((Category.assoc _ _ _).trans he.symm)
    _ = r.hom.ker := (X.homOfLE hWr).ker_comp_of_isSchemeTheoreticallyDominant _

end RationalMap

end AlgebraicGeometry.Scheme
