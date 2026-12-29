/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.PointLift.Basic
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Pencil

/-! # Simultaneous choice of a pencil member and a lift at a rational point -/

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

variable (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))

include hd

/-- Over a rational point away from the boundary member `b`, the normalized
pencil parameter and the lift are determined simultaneously. -/
theorem existsUnique_comp_eq_shift_map_sub_smul
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (s b : L ⟶ Modules.unit X) (hr : Function.Bijective (algebraMap R (X.residueField x)))
    (hb : x ∉ b.imageIdealSheaf.support) :
    ∃! z : R × (A ⟶ ((singleFunctor X.Modules 0).obj (Modules.unit X))⟦(1 : ℤ)⟧),
      i ≫ z.2 = ((singleFunctor X.Modules 0).map (s - z.1 • b))⟦1⟧' := by
  obtain ⟨c, hc, huniq⟩ := Hom.existsUnique_mem_support_imageIdealSheaf_sub_smul R e s b hr hb
  obtain ⟨f, hf, hu⟩ :=
    (existsUnique_comp_eq_shift_map_iff_mem_support_imageIdealSheaf e hx hδ hA hd _).mpr hc
  refine ⟨(c, f), hf, ?_⟩
  rintro ⟨d, g⟩ hg
  have he : d = c := huniq d
    ((exists_comp_eq_shift_map_iff_mem_support_imageIdealSheaf e hx hδ hA _).mp ⟨g, hg⟩)
  subst d
  exact Prod.ext rfl (hu g hg)

end AlgebraicGeometry.Scheme.Modules
