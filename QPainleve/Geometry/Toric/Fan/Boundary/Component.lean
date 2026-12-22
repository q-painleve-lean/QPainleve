/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Center
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Component
public import QPainleve.Geometry.Toric.BaseChange.Boundary.RayDivisor
public import QPainleve.Geometry.Toric.BaseChange.Boundary.StrictTransform
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon

import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Ray components of the toric boundary

Each ray divisor is a component of the reduced toric boundary through
`Ray.rayDivisorToBoundary`. The open orbit of a ray belongs to its component alone. The
binomial center is regular on its component, and its ideal in the boundary restricts to a
Cartier ideal on every component.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

local notation "D" => Φ.boundaryIdealSheaf k

variable (ρ : Φ.Ray) (hΦ : Φ.IsRegular)

variable (hdim : Module.finrank ℤ N = 2) {m : N →+ ℤ}
  (hm : m ρ.primitiveGenerator = 0) (hprim : Function.Surjective m)

private theorem comap_rayBoundaryIdeal_eq_ker_orbitToRayChart :
    (Φ.rayIdealSheaf k ρ).comap (Φ.affineChartι k ρ.toCone) =
      (ρ.orbitToRayChart (k := k) hdim hm hprim).ker := by
  rw [Φ.comap_affineChartι_rayIdealSheaf_of_le k ρ ρ.toCone le_rfl, Ray.ker_orbitToRayChart]

/-- The ray orbit as an open subscheme of its reduced ray divisor. -/
def Ray.orbitToComponent :
    Spec (.of (LaurentPolynomial k)) ⟶ (Φ.rayIdealSheaf k ρ).subscheme :=
  IsClosedImmersion.lift (Φ.rayIdealSheaf k ρ).subschemeι
    (ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone) (by
      rw [ker_subschemeι, Scheme.Hom.ker_comp,
        ← comap_rayBoundaryIdeal_eq_ker_orbitToRayChart k ρ hdim hm hprim]
      exact le_map_comap _ _)

/-- The ray orbit inclusion into the fan scheme factors through the ray divisor. -/
@[reassoc (attr := simp)]
theorem Ray.orbitToComponent_subschemeι :
    ρ.orbitToComponent k hdim hm hprim ≫ (Φ.rayIdealSheaf k ρ).subschemeι =
      ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone :=
  IsClosedImmersion.lift_fac _ _ _

instance Ray.isOpenImmersion_orbitToComponent :
    IsOpenImmersion (ρ.orbitToComponent k hdim hm hprim) :=
  MorphismProperty.of_isPullback
    (isPullback_of_isClosedImmersion (ρ.orbitToRayChart (k := k) hdim hm hprim)
      (Φ.rayIdealSheaf k ρ).subschemeι _ (Φ.affineChartι k ρ.toCone)
      (ρ.orbitToComponent_subschemeι k hdim hm hprim).symm
      (by rw [ker_subschemeι, comap_rayBoundaryIdeal_eq_ker_orbitToRayChart k ρ hdim hm hprim]))
    (Φ.isOpenImmersion_affineChartι k ρ.toCone)

/-- The ray orbit inclusion into the full boundary factors through the ray divisor. -/
@[reassoc (attr := simp)]
theorem Ray.orbitToComponent_rayDivisorToBoundary :
    ρ.orbitToComponent k hdim hm hprim ≫ ρ.rayDivisorToBoundary k =
      ρ.orbitToBoundary k hdim hm hprim := by
  rw [← cancel_mono (D).subschemeι]
  simp

/-- The open ray orbit is a morphism over the coefficient field. -/
instance Ray.isOver_orbitToComponent :
    (ρ.orbitToComponent k hdim hm hprim).IsOver (Spec (.of k)) where
  comp_over := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, ρ.orbitToComponent_subschemeι k,
      Category.assoc, comp_over, Ray.orbitToRayChart_def]
    exact comp_over (Spec.map (CommRingCat.ofHom
      (ρ.orbitCoordinateMap k hdim hm hprim).toRingHom)) (Spec (.of k))

/-- The binomial center on its own reduced ray divisor. -/
def Ray.binomialCenterOnComponent (c : kˣ) :
    Spec (.of k) ⟶ (Φ.rayIdealSheaf k ρ).subscheme :=
  Spec.map (CommRingCat.ofHom (laurentEval ((-1 : kˣ) * c⁻¹)).toRingHom) ≫
    ρ.orbitToComponent k hdim hm hprim

/-- In Laurent coordinates the center is evaluation at the root `-c⁻¹` of the binomial. -/
theorem Ray.binomialCenterOnComponent_eq (c : kˣ) :
    ρ.binomialCenterOnComponent k hdim hm hprim c =
      Spec.map (CommRingCat.ofHom (laurentEval ((-1 : kˣ) * c⁻¹)).toRingHom) ≫
        ρ.orbitToComponent k hdim hm hprim :=
  (rfl)

/-- The center on its ray component maps to the binomial center on the full boundary. -/
@[reassoc (attr := simp)]
theorem Ray.binomialCenterOnComponent_rayDivisorToBoundary (c : kˣ) :
    ρ.binomialCenterOnComponent k hdim hm hprim c ≫ ρ.rayDivisorToBoundary k =
      ρ.binomialCenterOnBoundary k hdim hm hprim c := by
  rw [Ray.binomialCenterOnComponent_eq, Category.assoc, Ray.orbitToComponent_rayDivisorToBoundary]
  apply (cancel_mono (D).subschemeι).mp
  rw [Category.assoc, Ray.orbitToBoundary_comp_subschemeι,
    Ray.binomialCenterOnBoundary_comp_subschemeι, Ray.binomialCenter_def,
    Ray.orbitToRayChart_def, ← Spec.map_comp_assoc, Ray.binomialCenterEval_def]
  rfl

private theorem rayDivisorToBoundary_binomialCenterOnComponent_apply (c : kˣ) (z : Spec (.of k)) :
    ρ.rayDivisorToBoundary k (ρ.binomialCenterOnComponent k hdim hm hprim c z) =
      ρ.binomialCenterOnBoundary k hdim hm hprim c z := by
  rw [← Scheme.Hom.comp_apply, Ray.binomialCenterOnComponent_rayDivisorToBoundary]

private theorem smoothOfRelativeDimension_orbitToComponent :
    SmoothOfRelativeDimension 1
      (ρ.orbitToComponent k hdim hm hprim ≫
        (Φ.rayIdealSheaf k ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k) := by
  have h : ρ.orbitToComponent k hdim hm hprim ≫ (Φ.rayIdealSheaf k ρ).subschemeι =
      ρ.orbitToBoundary k hdim hm hprim ≫ (D).subschemeι := by
    rw [← ρ.rayDivisorToBoundary_subschemeι k, Ray.orbitToComponent_rayDivisorToBoundary_assoc]
  simpa only [← Category.assoc, h] using
    ρ.smoothOfRelativeDimension_orbitToBoundary k hdim hm hprim

private theorem isRegularLocalRing_stalk_binomialCenterOnComponent (c : kˣ) :
    IsRegularLocalRing ((Φ.rayIdealSheaf k ρ).subscheme.presheaf.stalk
      (ρ.binomialCenterOnComponent k hdim hm hprim c (IsLocalRing.closedPoint k))) := by
  let j := ρ.orbitToComponent k hdim hm hprim
  let f := j ≫ (Φ.rayIdealSheaf k ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_orbitToComponent k ρ hdim
    hm hprim
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion j _).mpr
    (isRegularLocalRing_stalk_of_smooth f _)

private theorem isEffectiveCartier_ker_binomialCenterOnComponent (c : kˣ) :
    (ρ.binomialCenterOnComponent k hdim hm hprim c).ker.IsEffectiveCartier := by
  let j := ρ.orbitToComponent k hdim hm hprim
  let U := j.opensRange
  let t := ρ.binomialCenterOnComponent k hdim hm hprim c
  let f := (Φ.rayIdealSheaf k ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k
  have hf : t ≫ f = 𝟙 _ := by
    simp only [t, f, ← ρ.rayDivisorToBoundary_subschemeι k, ← Category.assoc,
      Ray.binomialCenterOnComponent_rayDivisorToBoundary,
      Ray.binomialCenterOnBoundary_comp_subschemeι, Ray.binomialCenter_comp_structureMap]
  have : IsClosedImmersion (t ≫ ρ.rayDivisorToBoundary k) := by
    simp only [t, Ray.binomialCenterOnComponent_rayDivisorToBoundary]
    infer_instance
  have : IsClosedImmersion t := IsClosedImmersion.of_comp_isClosedImmersion t
    (ρ.rayDivisorToBoundary k)
  have hU : Set.range t ⊆ U := by
    simpa only [t, Ray.binomialCenterOnComponent, U, j, Scheme.Hom.coe_opensRange,
      Scheme.Hom.comp_base, TopCat.coe_comp] using Set.range_comp_subset_range _ _
  let a := IsOpenImmersion.isoOfRangeEq j U.ι U.range_ι.symm
  have ha : a.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι U.range_ι.symm
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).respectsIso
  have : SmoothOfRelativeDimension 1 (U.ι ≫ f) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) a.hom,
      ← Category.assoc, ha]
    exact smoothOfRelativeDimension_orbitToComponent k ρ hdim hm hprim
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id t hf U hU

private theorem binomialCenter_notMem_range_rayDivisorToBoundary {τ : Φ.Ray} (hne : ρ ≠ τ)
    (c : kˣ) :
    ρ.binomialCenterOnBoundary k hdim hm hprim c (IsLocalRing.closedPoint k) ∉
      Set.range (τ.rayDivisorToBoundary k) := by
  have hle : ¬ τ.toCone ≤ ρ.toCone := by
    intro h
    have heq : τ.toToricRay Φ ρ.toCone h = ρ.toToricRay Φ ρ.toCone le_rfl := by
      apply ToricRay.eq_of_toPointedCone_le (Φ.isToricCone ρ.toCone.property).salient
      simpa only [Ray.toPointedCone_toToricRay] using Subtype.coe_le_coe.mpr h
    exact hne (Subtype.ext (Subtype.ext
      (by simpa only [Ray.toPointedCone_toToricRay] using
        (congrArg ToricRay.toPointedCone heq).symm)))
  let a := Φ.affineChartι k ρ.toCone
  let z : Spec (.of k) := IsLocalRing.closedPoint k
  have hdisj : a ⁻¹ᵁ (Φ.rayIdealSheaf k τ).support.compl = ⊤ :=
    (comap_eq_top_iff _ _).mp (Φ.comap_affineChartι_rayIdealSheaf_of_not_le k τ ρ.toCone hle)
  have hpre (x : affineChart k Φ.lattice ρ.toCone.val) :
      x ∈ a ⁻¹ᵁ (Φ.rayIdealSheaf k τ).support.compl := by
    rw [hdisj]
    trivial
  have hpt : ρ.binomialCenter k hdim hm hprim c z ∈
      (Φ.rayIdealSheaf k τ).support.compl := by
    rw [Ray.binomialCenter_def, Scheme.Hom.comp_apply]
    exact hpre _
  rintro ⟨q, hq⟩
  have heq := congrArg (fun x ↦ (D).subschemeι x) hq
  simp only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] at heq
  have hcenter := congrArg (fun g : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦ g z)
    (ρ.binomialCenterOnBoundary_comp_subschemeι k hdim hm hprim c)
  rw [Scheme.Hom.comp_apply] at hcenter
  have hqmem : (Φ.rayIdealSheaf k τ).subschemeι q ∈
      ((Φ.rayIdealSheaf k τ).support : Set (Φ.finiteFanScheme k)) :=
    (Φ.rayIdealSheaf k τ).range_subschemeι ▸ Set.mem_range_self q
  exact hpt ((heq.trans hcenter) ▸ hqmem)
variable (c : kˣ) (τ : Φ.Ray)

local notation "center" => Ray.binomialCenterOnBoundary ρ k hdim hm hprim c
local notation "z" => (IsLocalRing.closedPoint k : Spec (CommRingCat.of k))

/-- A binomial center lies on precisely the boundary component of its ray. -/
theorem Ray.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff :
    center z ∈ Set.range (τ.rayDivisorToBoundary k) ↔ ρ = τ := by
  refine ⟨fun h ↦ of_not_not (fun hn ↦
    binomialCenter_notMem_range_rayDivisorToBoundary k ρ hdim hm hprim hn c h), ?_⟩
  rintro rfl
  exact ⟨_, rayDivisorToBoundary_binomialCenterOnComponent_apply k ρ hdim hm hprim c z⟩

/-- In the ambient toric surface a binomial center belongs exactly to its own ray divisor. -/
theorem Ray.binomialCenter_mem_support_rayBoundaryIdeal_iff :
    ρ.binomialCenter k hdim hm hprim c z ∈ (Φ.rayIdealSheaf k τ).support ↔ ρ = τ := by
  let q : Spec (.of k) := z
  have h : (D).subschemeι (center q) = ρ.binomialCenter k hdim hm hprim c q :=
    (Scheme.Hom.comp_apply (center) (D).subschemeι q).symm.trans
      (congrArg (fun f : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦ f q)
        (ρ.binomialCenterOnBoundary_comp_subschemeι k hdim hm hprim c))
  have hrange : Set.range (τ.rayDivisorToBoundary k ≫ (D).subschemeι) =
      (D).subschemeι '' Set.range (τ.rayDivisorToBoundary k) := by
    rw [← Set.range_comp']
    exact congrArg Set.range (funext (Scheme.Hom.comp_apply (τ.rayDivisorToBoundary k)
      (D).subschemeι))
  rw [← SetLike.mem_coe, ← range_subschemeι, ← τ.rayDivisorToBoundary_subschemeι k, hrange,
    ← h, (D).subschemeι.isClosedEmbedding.injective.mem_set_image]
  exact ρ.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff k hdim hm hprim c τ

include hΦ in
/-- A binomial point lies on its ray divisor away from the residual toric boundary. -/
theorem Ray.binomialCenter_mem_support_sdiff_colon :
    ρ.binomialCenter k hdim hm hprim c (z : Spec (.of k)) ∈
      ((Φ.rayIdealSheaf k ρ).support : Set (Φ.finiteFanScheme k)) \
        ((D).colon (Φ.rayIdealSheaf k ρ)).support := by
  let j := Φ.affineChartι k ρ.toCone
  let C := Φ.rayIdealSheaf k ρ
  have hDC : D ≤ C := boundaryIdealSheaf_le_rayIdealSheaf k ρ
  have hC := Φ.isEffectiveCartier_rayIdealSheaf k hΦ ρ
  have hcart : (C.comap j).IsEffectiveCartier := hC.comap j
  have heq : (D).comap j = C.comap j := by
    rw [comap_rayBoundaryIdeal_eq_ker_orbitToRayChart k ρ hdim hm hprim]
    simpa only [ker_subschemeι] using
      ker_eq_comap_of_isPullback _ (ρ.isPullback_orbitToBoundary k hdim hm hprim) |>.symm
  have hres : ((D).colon C).comap j = ⊤ := by
    rw [comap_colon _ _ hC.locallyPrincipal hDC j hcart, heq, colon_self]
  constructor
  · exact (ρ.binomialCenter_mem_support_rayBoundaryIdeal_iff k hdim hm hprim c ρ).mpr rfl
  · have hx : ρ.binomialCenter k hdim hm hprim c (z : Spec (.of k)) ∈ Set.range j := by
      rw [Ray.binomialCenter_def]
      exact Set.mem_range_self _
    obtain ⟨x, hx⟩ := hx
    rw [← hx]
    intro hmem
    have hx' : x ∈ (((D).colon C).comap j).support := by
      simpa only [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage]
        using hmem
    rwa [hres, support_top] at hx'

/-- On a different ray, the restricted binomial center ideal is the unit ideal. -/
theorem Ray.comap_ker_binomialCenterOnBoundary_eq_top_of_ne (hne : ρ ≠ τ) :
    (center).ker.comap (τ.rayDivisorToBoundary k) = ⊤ := by
  have hnot :=
    (ρ.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff k hdim hm hprim c τ).not.mpr hne
  rw [comap_eq_top_iff, ← Opens.coe_eq_univ, Scheme.Hom.coe_preimage, Closeds.coe_compl,
    Scheme.Hom.support_ker, (center).isClosedEmbedding.isClosed_range.closure_eq,
    Set.range_eq_singleton (f := center) (fun q ↦ congrArg center (Subsingleton.elim q z)),
    Set.eq_univ_iff_forall]
  exact fun q hq ↦ hnot ⟨q, hq⟩

/-- The ideal of a binomial center restricts to a Cartier ideal on every reduced ray
component. Away from the ray of the center the restricted ideal is the unit ideal. -/
theorem Ray.isEffectiveCartier_comap_ker_binomialCenterOnBoundary :
    ((center).ker.comap (τ.rayDivisorToBoundary k)).IsEffectiveCartier := by
  by_cases h : ρ = τ
  · subst τ
    have hcomp := ρ.binomialCenterOnComponent_rayDivisorToBoundary k hdim hm hprim c
    rw [← hcomp, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
    exact isEffectiveCartier_ker_binomialCenterOnComponent k ρ hdim hm hprim c
  · rw [ρ.comap_ker_binomialCenterOnBoundary_eq_top_of_ne k hdim hm hprim c τ h]
    exact isEffectiveCartier_top _

/-- A point on a reduced ray component above a binomial center has regular local ring. -/
theorem Ray.isRegularLocalRing_stalk_of_rayDivisorToBoundary_eq_binomialCenter
    (q : (Φ.rayIdealSheaf k τ).subscheme) (hq : τ.rayDivisorToBoundary k q = center z) :
    IsRegularLocalRing ((Φ.rayIdealSheaf k τ).subscheme.presheaf.stalk q) := by
  have h :=
    (ρ.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff k hdim hm hprim c τ).mp ⟨q, hq⟩
  subst τ
  let t := ρ.binomialCenterOnComponent k hdim hm hprim c
  have hEq : q = t z := (ρ.rayDivisorToBoundary k).isClosedEmbedding.injective
    (hq.trans (rayDivisorToBoundary_binomialCenterOnComponent_apply k ρ hdim hm hprim c z).symm)
  exact hEq ▸ isRegularLocalRing_stalk_binomialCenterOnComponent k ρ hdim hm hprim c

end TauCeti.Toric.Fan
