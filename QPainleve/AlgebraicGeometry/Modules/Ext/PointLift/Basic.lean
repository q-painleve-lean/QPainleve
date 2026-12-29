/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Ext.TwoExtension
public import QPainleve.AlgebraicGeometry.Modules.Ext.Vanishing
public import QPainleve.AlgebraicGeometry.Modules.Ext.DepthAtPoint

/-! # Lifting sections through two-extensions by closed points

The vanishing and uniqueness tests use a rank-one frame only at the given point.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated
open DerivedCategory TauCeti.AlgebraicGeometry IsLocalRing

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
  {x : X} {L : X.Modules} [L.IsQuasicoherent]
  (e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] L.presheaf.stalk x)
  {A : DerivedCategory X.Modules}
  {i : ((singleFunctor X.Modules 0).obj L)⟦(1 : ℤ)⟧ ⟶ A}
  {p : A ⟶ (singleFunctor X.Modules 0).obj (skyscraperResidueField x)}
  {δ : Ext.{u} (skyscraperResidueField x) L 2}
  (hx : IsClosed ({x} : Set X)) (hδ : δ ≠ 0)
  (hA : Triangle.mk i p (δ.hom ≫
    (shiftFunctorAdd' (DerivedCategory X.Modules) (1 : ℤ) 1 2 rfl).hom.app
      ((singleFunctor X.Modules 0).obj L)) ∈ distTriang _)

include e hx hδ hA

/-- Extending a section across a nonzero two-extension by a closed point
is equivalent to vanishing there. No regularity of the section is needed. -/
theorem exists_comp_eq_shift_map_iff_mem_support_imageIdealSheaf
    (s : L ⟶ Modules.unit X) :
    (∃ a : A ⟶ ((singleFunctor X.Modules 0).obj (Modules.unit X))⟦(1 : ℤ)⟧,
      i ≫ a = ((singleFunctor X.Modules 0).map s)⟦1⟧') ↔ x ∈ s.imageIdealSheaf.support :=
  (exists_comp_eq_shift_map_iff hA).trans
    (s.comp_mk₀_eq_zero_iff_mem_support_imageIdealSheaf e hx hδ)

variable (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))

include hd

/-- In depth at least two the lift of any section vanishing at the point is unique. -/
theorem existsUnique_comp_eq_shift_map_iff_mem_support_imageIdealSheaf
    (s : L ⟶ Modules.unit X) :
    (∃! a : A ⟶ ((singleFunctor X.Modules 0).obj (Modules.unit X))⟦(1 : ℤ)⟧,
      i ≫ a = ((singleFunctor X.Modules 0).map s)⟦1⟧') ↔ x ∈ s.imageIdealSheaf.support := by
  have := subsingleton_ext_skyscraperResidueField_of_lt_stalkDepth
    (M := Modules.unit X) hx (n := 1) (by
      change _ < stalkDepth (SheafOfModules.unit X.ringCatSheaf) x
      rw [stalkDepth_unit]
      exact lt_of_lt_of_le (by norm_num) hd)
  exact (existsUnique_comp_eq_shift_map_iff hA).trans
    (s.comp_mk₀_eq_zero_iff_mem_support_imageIdealSheaf e hx hδ)

end AlgebraicGeometry.Scheme.Modules
