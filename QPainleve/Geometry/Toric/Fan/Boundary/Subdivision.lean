/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import QPainleve.Geometry.Toric.BaseChange.FiniteType
public import QPainleve.Geometry.Toric.Fan.Boundary.InternalCenter
public import QPainleve.Geometry.Toric.Fan.Boundary.Ideal
public import QPainleve.Geometry.Toric.Fan.Subdivision.FunctionField

import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import QPainleve.AlgebraicGeometry.Morphisms.Pullback.IsoLocus
import QPainleve.AlgebraicGeometry.Scheme.FunctionField
import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision
import QPainleve.Geometry.Toric.BaseChange.Subfan
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.LocalRing.Basic

/-!
# The boundary under a fan subdivision

The inverse image of the dense torus under a subdivision is the dense torus.
Consequently the reduced inverse image of the toric boundary is the toric
boundary of the subdividing fan. Every old ray survives and its affine chart is unchanged.
In particular, each binomial center on the old boundary pulls back to the center with
the same primitive orbit character and parameter.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

section Boundary

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)
  (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones)

/-- The reduced inverse image of the toric boundary is the boundary of the subdivision. -/
theorem radical_comap_boundaryIdeal :
    ((Ψ.boundaryIdeal hΨ).comap h.toFanHom.algebraicMap).radical = Φ.boundaryIdeal hΦ := by
  rw [Ψ.boundaryIdeal_def, Φ.boundaryIdeal_def, radical_comap_vanishingIdeal]
  congr 1
  apply SetLike.coe_injective
  rw [Closeds.coe_preimage, Closeds.coe_mk,
    Set.preimage_compl, h.preimage_range_denseTorusι hΦ hΨ]
  rfl

/-- An isomorphism over a subdivision morphism identifies the reduced inverse image
of the original boundary with the boundary of the subdivision. -/
theorem radical_comap_boundaryIdeal_of_iso {Y : Scheme.{u}}
    (f : Y ⟶ Ψ.algebraicRealization) (e : Φ.algebraicRealization ≅ Y)
    (he : e.hom ≫ f = h.toFanHom.algebraicMap) :
    (((Ψ.boundaryIdeal hΨ).comap f).radical).comap e.hom = Φ.boundaryIdeal hΦ := by
  rw [← radical_comap_of_isOpenImmersion, ← comap_comp, he, h.radical_comap_boundaryIdeal hΦ hΨ]

/-- The subdivision morphism restricted to the reduced toric boundaries. -/
noncomputable def boundaryMap :
    (Φ.boundaryIdeal hΦ).subscheme ⟶ (Ψ.boundaryIdeal hΨ).subscheme :=
  subschemeMap _ _ h.toFanHom.algebraicMap (le_map_iff_comap_le.mpr
    ((le_radical _).trans_eq (h.radical_comap_boundaryIdeal hΦ hΨ)))

/-- The boundary map commutes with the ambient toric morphism. -/
@[reassoc (attr := simp)]
theorem boundaryMap_comp_subschemeι :
    (h.boundaryMap hΦ hΨ) ≫ (Ψ.boundaryIdeal hΨ).subschemeι =
      (Φ.boundaryIdeal hΦ).subschemeι ≫ h.toFanHom.algebraicMap :=
  subschemeMap_subschemeι _ _ _ _

end Boundary

section Over

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)
  (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones)

/-- A toric subdivision restricts to a morphism of boundaries over the ground field. -/
instance isOver_boundaryMap : (h.boundaryMap hΦ hΨ).IsOver (Spec (.of ℂ)) := ⟨by
  rw [over_eq_subschemeι_comp, ← Category.assoc, boundaryMap_comp_subschemeι,
    Category.assoc, Ψ.algebraicRealization_over,
    FanHom.algebraicMap_comp_algebraicRealizationStructureMap,
    ← Φ.algebraicRealization_over, ← over_eq_subschemeι_comp]⟩

end Over

section RayPoints

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

/-- Under subdivision the generic point of an old ray maps to the original generic point. -/
theorem algebraicMap_rayBoundaryPoint_liftRay (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
    (ρ : Ψ.Ray) :
    h.toFanHom.algebraicMap (Φ.rayBoundaryPoint hΦ (h.liftRay ρ)).val =
      (Ψ.rayBoundaryPoint hΨ ρ).val := by
  rw [h.toFanHom.algebraicMap_eq_finiteFanSchemeHom,
    ← Φ.finiteFanSchemeComplexIso_hom_rayBoundaryChartPoint, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply Φ.finiteFanSchemeComplexIso.hom, Iso.hom_inv_id,
    Scheme.Hom.id_base, TopCat.coe_id, id_eq, Scheme.Hom.comp_apply,
    h.finiteFanSchemeHom_rayBoundaryChartPoint_liftRay ℂ hΦ hΨ,
    Ψ.finiteFanSchemeComplexIso_hom_rayBoundaryChartPoint]

end RayPoints

section Valuation

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

/-- Subdivision preserves the order of every rational function along each old boundary ray. -/
theorem ord_functionFieldMap_liftRay (k : Type u) [Field k] [Nonempty Φ.cones] [Nonempty Ψ.cones]
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (ρ : Ψ.Ray)
    (g : (Ψ.finiteFanScheme k).functionField) :
    (Φ.finiteFanScheme k).ord ((h.toFanHom.finiteFanSchemeHom k).functionFieldMap g)
        (Φ.rayBoundaryChartPoint (R := k) hΦ (h.liftRay ρ)).val =
      (Ψ.finiteFanScheme k).ord g (Ψ.rayBoundaryChartPoint (R := k) hΨ ρ).val := by
  let j := Φ.affineChartι k (h.liftRay ρ).toCone
  let j' : affineChart k Φ.lattice (h.liftRay ρ).toCone.val ⟶ (Ψ.finiteFanScheme k) :=
    Ψ.affineChartι k ρ.toCone
  have : IsOpenImmersion j' := inferInstanceAs (IsOpenImmersion (Ψ.affineChartι k ρ.toCone))
  let X := affineChart k Φ.lattice (h.liftRay ρ).toCone.val
  let x : AlgebraicGeometry.CodimensionOnePoint X :=
    (isRegular_iff.1 hΦ _ (h.ray_mem ρ)).rayChartPoint Φ.lattice
      (Φ.isToricCone (h.ray_mem ρ)) ((h.liftRay ρ).toToricRay Φ (h.liftRay ρ).toCone le_rfl) k
  have hchart : j ≫ (h.toFanHom.finiteFanSchemeHom k) = j' :=
    h.affineChartι_comp_finiteFanSchemeHom k (h.ray_mem ρ) ρ.toCone.property
  have hx : j x.val = (Φ.rayBoundaryChartPoint (R := k) hΦ (h.liftRay ρ)).val :=
    (Fan.coe_rayBoundaryChartPoint (R := k) _ _ _).symm
  have hy : j' x.val = (Ψ.rayBoundaryChartPoint (R := k) hΨ ρ).val := by
    calc
      j' x.val = (h.toFanHom.finiteFanSchemeHom k) (j x.val) :=
        (congrArg (fun f ↦ f x.val) hchart.symm).trans (Scheme.Hom.comp_apply _ _ _)
      _ = _ := by rw [hx, h.finiteFanSchemeHom_rayBoundaryChartPoint_liftRay k hΦ hΨ]
  have : Nonempty X := ⟨x.val⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion j
  rw [← hx, ← hy, ← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap j _ x.val,
    ← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap j' _ x.val]
  exact congrArg (fun a ↦ (affineChart k Φ.lattice (h.liftRay ρ).toCone.val).ord a x.val)
    (ConcreteCategory.congr_hom ((Scheme.Hom.functionFieldMap_comp j _).symm.trans
      (Scheme.Hom.functionFieldMap_congr hchart)) g)

end Valuation

section NativeCenters

variable (k : Type u) [Field k]

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

variable (ρ : Ψ.Ray) {m : N →+ ℤ} (hdim : Module.finrank ℤ N = 2)
  (hm : m ρ.primitiveGenerator = 0) (hp : Function.Surjective m) (c : kˣ)

local notation "s" => ρ.binomialCenter hdim hm hp c
local notation "s'" =>
  Ray.binomialCenter (liftRay h ρ) hdim (m := m)
    (Eq.trans (congrArg m (primitiveGenerator_liftRay h ρ)) hm) hp c

private theorem binomialCenterEval_liftRay :
    (h.liftRay ρ).binomialCenterEval k hdim ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm)
      hp c = ρ.binomialCenterEval k hdim hm hp c := by
  let a := (h.liftRay ρ).binomialCenterEval k hdim
    ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm) hp c
  let b := ρ.binomialCenterEval k hdim hm hp c
  have hker : RingHom.ker a = RingHom.ker b := by
    dsimp only [a, b]
    rw [Ray.ker_binomialCenterEval, Ray.ker_binomialCenterEval]
    have hχ : (h.liftRay ρ).chartCharacter
        ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm) = ρ.chartCharacter hm :=
      Subtype.ext (by simp only [Ray.coe_chartCharacter])
    rw [h.liftRay_toToricRay, hχ]
    rfl
  let r := Algebra.ofId k (_root_.IsLocalRing.ResidueField k)
  have he : r.comp a = r.comp b := by
    apply TauCeti.IsLocalRing.algHom_residueField_eq_of_ker_eq
    exact (RingHom.ker_comp_of_injective a.toRingHom r.toRingHom.injective).trans
      (hker.trans (RingHom.ker_comp_of_injective b.toRingHom r.toRingHom.injective).symm)
  exact AlgHom.ext fun x ↦ r.toRingHom.injective (congrArg (fun e ↦ e x) he)

/-- The subdivision morphism agrees on old ray centers with the identification of their charts. -/
@[reassoc (attr := simp)]
theorem binomialCenter_comp_finiteFanSchemeHom :
    s' ≫ (h.toFanHom.finiteFanSchemeHom k) = s := by
  have hchart : Φ.affineChartι k (h.liftRay ρ).toCone ≫ (h.toFanHom.finiteFanSchemeHom k) =
      Ψ.affineChartι k ρ.toCone :=
    h.affineChartι_comp_finiteFanSchemeHom k (h.ray_mem ρ) ρ.toCone.property
  rw [Ray.binomialCenter_def, Category.assoc, hchart, Ray.binomialCenter_def,
    h.binomialCenterEval_liftRay k ρ hdim hm hp c]
  rfl

end NativeCenters

variable (k : Type u) [Field k] in
/-- When a subdivision lifts a ray, its binomial center expressed in the determinant
character of a fixed lattice basis projects to the binomial center with the original
parameter in that basis. -/
theorem binomialCenter_liftRay_comp_finiteFanSchemeHom
    {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ) (ρ : Ψ.Ray)
    (b : Module.Basis (Fin 2) ℤ N) (c : kˣ) :
    let τ := h.liftRay ρ
    let hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
    τ.binomialCenter hdim (b.detDualEquiv_self τ.primitiveGenerator)
        (τ.surjective_detCharacter b) c ≫ (h.toFanHom.finiteFanSchemeHom k) =
      ρ.binomialCenter hdim (b.detDualEquiv_self ρ.primitiveGenerator)
        (ρ.surjective_detCharacter b) c := by
  intro τ hdim
  let χ := (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom
  -- Transport the vanishing and surjectivity proofs together with the orbit character.
  have lift (m : N →+ ℤ) (hm : m = χ) (hz : m τ.primitiveGenerator = 0)
      (hs : Function.Surjective m) :
      τ.binomialCenter hdim hz hs c ≫ (h.toFanHom.finiteFanSchemeHom k) =
        ρ.binomialCenter hdim (b.detDualEquiv_self ρ.primitiveGenerator)
          (ρ.surjective_detCharacter b) c := by
    subst m
    exact h.binomialCenter_comp_finiteFanSchemeHom k ρ hdim
      (b.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter b) c
  exact lift _ (congrArg (fun z ↦ (b.detDualEquiv z).toAddMonoidHom)
    (h.primitiveGenerator_liftRay ρ)) _ _

section NativeCenters

variable (k : Type u) [Field k]

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

variable (ρ : Ψ.Ray) {m : N →+ ℤ} (hdim : Module.finrank ℤ N = 2)
  (hm : m ρ.primitiveGenerator = 0) (hp : Function.Surjective m) (c : kˣ)

local notation "s" => ρ.binomialCenter hdim hm hp c
local notation "s'" =>
  Ray.binomialCenter (liftRay h ρ) hdim (m := m)
    (Eq.trans (congrArg m (primitiveGenerator_liftRay h ρ)) hm) hp c

private theorem binomialCenterEval_liftRay :
    (h.liftRay ρ).binomialCenterEval k hdim ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm)
      hp c = ρ.binomialCenterEval k hdim hm hp c := by
  let a := (h.liftRay ρ).binomialCenterEval k hdim
    ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm) hp c
  let b := ρ.binomialCenterEval k hdim hm hp c
  have hker : RingHom.ker a = RingHom.ker b := by
    dsimp only [a, b]
    rw [Ray.ker_binomialCenterEval, Ray.ker_binomialCenterEval]
    have hχ : (h.liftRay ρ).chartCharacter
        ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm) = ρ.chartCharacter hm :=
      Subtype.ext (by simp only [Ray.coe_chartCharacter])
    rw [h.liftRay_toToricRay, hχ]
    rfl
  let r := Algebra.ofId k (_root_.IsLocalRing.ResidueField k)
  have he : r.comp a = r.comp b := by
    apply TauCeti.IsLocalRing.algHom_residueField_eq_of_ker_eq
    exact (RingHom.ker_comp_of_injective a.toRingHom r.toRingHom.injective).trans
      (hker.trans (RingHom.ker_comp_of_injective b.toRingHom r.toRingHom.injective).symm)
  exact AlgHom.ext fun x ↦ r.toRingHom.injective (congrArg (fun e ↦ e x) he)

/-- The subdivision morphism agrees on old ray centers with the identification of their charts. -/
@[reassoc (attr := simp)]
theorem binomialCenter_comp_finiteFanSchemeHom :
    s' ≫ (h.toFanHom.finiteFanSchemeHom k) = s := by
  have hchart : Φ.affineChartι k (h.liftRay ρ).toCone ≫ (h.toFanHom.finiteFanSchemeHom k) =
      Ψ.affineChartι k ρ.toCone :=
    h.affineChartι_comp_finiteFanSchemeHom k (h.ray_mem ρ) ρ.toCone.property
  rw [Ray.binomialCenter_def, Category.assoc, hchart, Ray.binomialCenter_def,
    h.binomialCenterEval_liftRay k ρ hdim hm hp c]
  rfl

end NativeCenters

variable (k : Type u) [Field k] in
/-- When a subdivision lifts a ray, its binomial center expressed in the determinant
character of a fixed lattice basis projects to the binomial center with the original
parameter in that basis. -/
theorem binomialCenter_liftRay_comp_finiteFanSchemeHom
    {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ) (ρ : Ψ.Ray)
    (b : Module.Basis (Fin 2) ℤ N) (c : kˣ) :
    let τ := h.liftRay ρ
    let hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
    τ.binomialCenter hdim (b.detDualEquiv_self τ.primitiveGenerator)
        (τ.surjective_detCharacter b) c ≫ (h.toFanHom.finiteFanSchemeHom k) =
      ρ.binomialCenter hdim (b.detDualEquiv_self ρ.primitiveGenerator)
        (ρ.surjective_detCharacter b) c := by
  intro τ hdim
  let χ := (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom
  -- Transport the vanishing and surjectivity proofs together with the orbit character.
  have lift (m : N →+ ℤ) (hm : m = χ) (hz : m τ.primitiveGenerator = 0)
      (hs : Function.Surjective m) :
      τ.binomialCenter hdim hz hs c ≫ (h.toFanHom.finiteFanSchemeHom k) =
        ρ.binomialCenter hdim (b.detDualEquiv_self ρ.primitiveGenerator)
          (ρ.surjective_detCharacter b) c := by
    subst m
    exact h.binomialCenter_comp_finiteFanSchemeHom k ρ hdim
      (b.detDualEquiv_self ρ.primitiveGenerator) (ρ.surjective_detCharacter b) c
  exact lift _ (congrArg (fun z ↦ (b.detDualEquiv z).toAddMonoidHom)
    (h.primitiveGenerator_liftRay ρ)) _ _

section Centers

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)

variable (ρ : Ψ.Ray) {m : N →+ ℤ} (hdim : Module.finrank ℤ N = 2)
  (hm : m ρ.primitiveGenerator = 0) (hp : Function.Surjective m) (c : ℂˣ)

local notation "s" =>
  Ray.binomialCenter ρ hdim hm hp c ≫ Iso.hom (Fan.finiteFanSchemeComplexIso Ψ)
local notation "s₀" =>
  Ray.binomialCenter (liftRay h ρ) hdim (m := m)
    (Eq.trans (congrArg m (primitiveGenerator_liftRay h ρ)) hm) hp c
local notation "s'" => s₀ ≫ Iso.hom (Fan.finiteFanSchemeComplexIso Φ)

/-- The subdivision morphism agrees on old ray centers with the identification of their charts. -/
@[reassoc (attr := simp)]
theorem binomialCenter_comp_algebraicMap :
    s₀ ≫ Φ.finiteFanSchemeComplexIso.hom ≫ h.toFanHom.algebraicMap = s := by
  rw [h.toFanHom.algebraicMap_eq_finiteFanSchemeHom, Iso.hom_inv_id_assoc,
    h.binomialCenter_comp_finiteFanSchemeHom_assoc ℂ ρ hdim hm hp c]

/-- Each binomial center on the old boundary belongs to the isomorphism locus. -/
theorem range_binomialCenter_subset_isoLocus :
    Set.range s ⊆ h.toFanHom.algebraicMap.isoLocus := by
  simp only [Ray.binomialCenter_def, Category.assoc,
    Fan.affineChartι_finiteFanSchemeComplexIso_hom, Scheme.Hom.comp_base, TopCat.coe_comp,
    Function.comp_assoc]
  exact (Set.range_comp_subset_range _ _).trans
    (h.range_affineToricChartι_subset_isoLocus (h.ray_mem ρ) ρ.toCone.property)

/-- The binomial section in the subdividing fan is the scheme-theoretic inverse image of
the original section. -/
theorem isPullback_binomialCenter :
    IsPullback s' (𝟙 _) h.toFanHom.algebraicMap s :=
  h.toFanHom.algebraicMap.isPullback_of_isIso_of_range_subset_isoLocus _ _ _
    (by simpa only [Category.assoc, Category.id_comp] using
      h.binomialCenter_comp_algebraicMap ρ hdim hm hp c)
    (h.range_binomialCenter_subset_isoLocus ρ hdim hm hp c)

/-- The comparison also identifies the centers as sections on the reduced boundaries. -/
@[reassoc (attr := simp)]
theorem binomialCenterOnBoundary_comp_boundaryMap :
    Ray.binomialCenterOnBoundary (h.liftRay ρ) hdim (m := m)
        ((congrArg m (h.primitiveGenerator_liftRay ρ)).trans hm) hp c ≫
      (Φ.boundarySubschemeComplexIso ⟨(h.liftRay ρ).toCone⟩).hom ≫
        h.boundaryMap ⟨(h.liftRay ρ).toCone⟩ ⟨ρ.toCone⟩ =
      ρ.binomialCenterOnBoundary hdim hm hp c ≫
        (Ψ.boundarySubschemeComplexIso ⟨ρ.toCone⟩).hom := by
  apply (cancel_mono (Ψ.boundaryIdeal ⟨ρ.toCone⟩).subschemeι).mp
  simp only [Category.assoc, boundaryMap_comp_subschemeι,
    Fan.boundarySubschemeComplexIso_hom_subschemeι_assoc,
    Fan.boundarySubschemeComplexIso_hom_subschemeι,
    Ray.binomialCenterOnBoundary_comp_subschemeι_assoc]
  simpa only [Category.assoc] using h.binomialCenter_comp_algebraicMap ρ hdim hm hp c

end Centers

/-- When a subdivision lifts a ray, its binomial center expressed in the determinant
character of a fixed lattice basis projects to the binomial center with the original
parameter in that basis. -/
theorem binomialCenter_liftRay_comp_algebraicMap
    {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ) (ρ : Ψ.Ray)
    (b : Module.Basis (Fin 2) ℤ N) (c : ℂˣ) :
    let τ := h.liftRay ρ
    let hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
    τ.binomialCenter hdim (b.detDualEquiv_self τ.primitiveGenerator)
        (τ.surjective_detCharacter b) c ≫ Φ.finiteFanSchemeComplexIso.hom ≫
          h.toFanHom.algebraicMap =
      ρ.binomialCenter hdim (b.detDualEquiv_self ρ.primitiveGenerator)
        (ρ.surjective_detCharacter b) c ≫ Ψ.finiteFanSchemeComplexIso.hom := by
  dsimp only
  rw [h.toFanHom.algebraicMap_eq_finiteFanSchemeHom, Iso.hom_inv_id_assoc,
    ← Category.assoc, h.binomialCenter_liftRay_comp_finiteFanSchemeHom ℂ ρ b c]

/-- Pullback to the refined boundary preserves each binomial center ideal on a lifted ray. -/
theorem comap_internalCenter {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ Ψ : Fan i} [hΦ₀ : Nonempty Φ.cones] [hΨ₀ : Nonempty Ψ.cones]
    (h : Ψ.IsSubdivision Φ) (b : Module.Basis (Fin 2) ℤ N) (ρ : Φ.Ray) (c : ℂˣ) :
    ((ρ.internalCenter b c).val.map (Φ.boundarySubschemeComplexIso hΦ₀).hom).comap
      (h.boundaryMap hΨ₀ hΦ₀) =
        ((h.liftRay ρ).internalCenter b c).val.map (Ψ.boundarySubschemeComplexIso hΨ₀).hom := by
  have hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let τ := h.liftRay ρ
  let μ := (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom
  have hμ : (b.detDualEquiv τ.primitiveGenerator).toAddMonoidHom = μ :=
    congrArg (fun v ↦ (b.detDualEquiv v).toAddMonoidHom) (h.primitiveGenerator_liftRay ρ)
  let p₀ : Spec (.of ℂ) ⟶ (Φ.toricBoundaryIdeal ℂ hΦ₀).subscheme :=
    ρ.binomialCenterOnBoundary hdim (m := μ) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
  let p := p₀ ≫ (Φ.boundarySubschemeComplexIso hΦ₀).hom
  let q₀ : Spec (.of ℂ) ⟶ (Ψ.toricBoundaryIdeal ℂ hΨ₀).subscheme :=
    τ.binomialCenterOnBoundary hdim (m := μ)
      ((congrArg μ (h.primitiveGenerator_liftRay ρ)).trans (b.detDualEquiv_self _))
      (ρ.surjective_detCharacter b) c
  let q := q₀ ≫ (Ψ.boundarySubschemeComplexIso hΨ₀).hom
  have : IsClosedImmersion (ρ.binomialCenter hdim (m := μ) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c) :=
    ρ.isClosedImmersion_binomialCenter hdim (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c
  have hpcomp : p ≫ (Φ.boundaryIdeal hΦ₀).subschemeι =
      ρ.binomialCenter hdim (m := μ) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c ≫ Φ.finiteFanSchemeComplexIso.hom := by
    simp only [p, Category.assoc, Fan.boundarySubschemeComplexIso_hom_subschemeι, p₀]
    rw [← Category.assoc, ρ.binomialCenterOnBoundary_comp_subschemeι hdim
      (m := μ) (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c]
  have hqcomp : q ≫ (Ψ.boundaryIdeal hΨ₀).subschemeι =
      τ.binomialCenter hdim (m := μ)
        ((congrArg μ (h.primitiveGenerator_liftRay ρ)).trans (b.detDualEquiv_self _))
        (ρ.surjective_detCharacter b) c ≫ Ψ.finiteFanSchemeComplexIso.hom := by
    simp only [q, Category.assoc, Fan.boundarySubschemeComplexIso_hom_subschemeι,
      q₀, Ray.binomialCenterOnBoundary_comp_subschemeι_assoc]
  have hp : (p ≫ (Φ.boundaryIdeal hΦ₀).subschemeι).ker.comap h.toFanHom.algebraicMap =
      (q ≫ (Ψ.boundaryIdeal hΨ₀).subschemeι).ker := by
    rw [hpcomp, hqcomp]
    exact (ker_eq_comap_of_isPullback _
      (h.isPullback_binomialCenter ρ hdim (m := μ) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c)).symm
  have hker : p.ker.comap (h.boundaryMap hΨ₀ hΦ₀) = q.ker := by
    rw [← p.comap_ker_comp_of_isClosedImmersion (Φ.boundaryIdeal hΦ₀).subschemeι, ← comap_comp,
      h.boundaryMap_comp_subschemeι, comap_comp, hp, q.comap_ker_comp_of_isClosedImmersion]
  rw [Ray.internalCenter_val, Ray.internalCenter_val, map_ker, map_ker]
  -- Transport the orbit character together with the proofs of vanishing and surjectivity.
  have hq' (m : N →+ ℤ) (hm : m = μ) (hz : m τ.primitiveGenerator = 0)
      (hs : Function.Surjective m) :
      (τ.binomialCenterOnBoundary hdim hz hs c ≫
        (Ψ.boundarySubschemeComplexIso hΨ₀).hom).ker = q.ker := by
    subst m
    rfl
  exact hker.trans (hq' _ hμ _ _).symm

section CenterTransport

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ F : Fan i}

local notation "X[" Δ "]" => Fan.algebraicRealization Δ
local notation "π[" H "]" => FanHom.algebraicMap (Fan.IsSubdivision.toFanHom H)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
local notation "dim(" b ")" =>
  Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "p[" A "," b "," ρ "," c "]" =>
  Fan.Ray.binomialCenter ρ dim(b)
    (Module.Basis.detDualEquiv_self b (Fan.Ray.primitiveGenerator ρ))
    (Fan.Ray.surjective_detCharacter ρ b) c ≫ Iso.hom (Fan.finiteFanSchemeComplexIso A)

/-- A lift of a binomial center to a common refinement projects to the distinguished
point on the other fan if the second subdivision contracts the lifted ray to that point. -/
theorem algebraicMap_eq_distinguishedPoint_of_binomialCenter
    (s : F.IsSubdivision Φ) (t : F.IsSubdivision Ψ) [Nonempty F.cones]
    (b : Module.Basis (Fin 2) ℤ N) (hF : F.IsRegular) (τ : Ψ.cones) (ρ : Φ.Ray)
    (hcontract : (Ψ.distinguishedPointHom τ).ker.comap π[t] =
      F.rayBoundaryIdeal hF (s.liftRay ρ))
    (c : ℂˣ) {z : X[F]} (hz : π[s] z = p[Φ,b,ρ,c] pt) :
    π[t] z = Ψ.distinguishedPointHom τ pt := by
  let q := p[F,b,s.liftRay ρ,c] pt
  have hq : π[s] q = p[Φ,b,ρ,c] pt := congrArg (fun f : S ⟶ X[Φ] ↦ f pt)
    (by simpa only [Category.assoc] using s.binomialCenter_liftRay_comp_algebraicMap ρ b c)
  have hi : p[Φ,b,ρ,c] pt ∈ (π[s]).isoLocus :=
    s.range_binomialCenter_subset_isoLocus ρ dim(b) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c (Set.mem_range_self pt)
  have hqz : q = z := (π[s]).injOn_preimage_isoLocus (by rwa [Set.mem_preimage, hq])
    (by rwa [Set.mem_preimage, hz]) (hq.trans hz.symm)
  have hs₀ := ((s.liftRay ρ).binomialCenter_mem_support_sdiff_colon ℂ hF dim(b)
    (b.detDualEquiv_self _) ((s.liftRay ρ).surjective_detCharacter b) c).1
  have heq := congrArg Scheme.IdealSheafData.support
    (F.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso hF (s.liftRay ρ))
  rw [support_comap] at heq
  have hs : q ∈ (F.rayBoundaryIdeal hF (s.liftRay ρ)).support := by
    rw [← heq] at hs₀
    exact hs₀
  let : IsClosedImmersion (Ψ.distinguishedPointHom τ) :=
    Ψ.isClosedImmersion_distinguishedPointHom τ
  rw [← hcontract, support_comap] at hs
  change π[t] q ∈ ((Ψ.distinguishedPointHom τ).ker.support : Set X[Ψ]) at hs
  rw [Scheme.Hom.support_ker,
    (Ψ.distinguishedPointHom τ).isClosedEmbedding.isClosed_range.closure_eq] at hs
  obtain ⟨x, hx⟩ := hs
  rw [← hqz, ← hx, Subsingleton.elim pt x]

/-- Binomial centers on a shared ray of two subdivisions lift to the same point of the
common refinement after expressing the parameter in the target basis. Both centers lie
in the isomorphism loci of the respective subdivision maps. -/
theorem exists_binomialCenter_lift_of_shared_ray
    (s : F.IsSubdivision Φ) (t : F.IsSubdivision Ψ)
    (ρ : Φ.Ray) (ρ' : Ψ.Ray) (hρ : ρ.primitiveGenerator = ρ'.primitiveGenerator)
    (b d : Module.Basis (Fin 2) ℤ N) (c : ℂˣ) :
    ∃ (c' : ℂˣ) (z : X[F]),
      π[s] z = p[Φ,b,ρ,c] pt ∧ π[t] z = p[Ψ,d,ρ',c'] pt ∧
      p[Φ,b,ρ,c] pt ∈ (π[s]).isoLocus ∧ p[Ψ,d,ρ',c'] pt ∈ (π[t]).isoLocus := by
  have hl : s.liftRay ρ = t.liftRay ρ' := Fan.Ray.primitiveGenerator_injective (by
    rw [s.primitiveGenerator_liftRay, t.primitiveGenerator_liftRay, hρ])
  obtain ⟨c', hc'⟩ := ρ'.exists_binomialCenter_eq_of_basis d b c
  let z := p[F,b,s.liftRay ρ,c] pt
  have hs := s.binomialCenter_liftRay_comp_algebraicMap ρ b c
  have ht := t.binomialCenter_liftRay_comp_algebraicMap ρ' b c
  dsimp only at hs ht
  have hsrc : π[s] z = p[Φ,b,ρ,c] pt := congrArg (fun a : S ⟶ X[Φ] ↦ a pt) hs
  have htgt : π[t] z = p[Ψ,d,ρ',c'] pt := by
    rw [hc']
    exact congrArg (fun a : S ⟶ X[Ψ] ↦ a pt) (hl ▸ ht)
  refine ⟨c', z, hsrc, htgt, ?_, ?_⟩
  · exact s.range_binomialCenter_subset_isoLocus ρ dim(b) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c (Set.mem_range_self pt)
  · exact t.range_binomialCenter_subset_isoLocus ρ' dim(d) (d.detDualEquiv_self _)
      (ρ'.surjective_detCharacter d) c' (Set.mem_range_self pt)

end CenterTransport

end TauCeti.Toric.Fan.IsSubdivision
