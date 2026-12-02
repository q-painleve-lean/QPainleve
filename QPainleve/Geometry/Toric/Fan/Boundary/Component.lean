/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Center
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Component
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon

import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.ClosedImmersion
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing

/-!
# Ray components of the toric boundary

A reduced ray divisor embeds in the reduced toric boundary. The ray's open orbit
belongs to that component alone. The binomial center is regular on its component,
and its ideal in the boundary restricts to a Cartier ideal on every component.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]

local notation "D" => Φ.toricBoundaryIdeal k inferInstance

variable (ρ : Φ.Ray) (hΦ : Φ.IsRegular)

variable (hdim : Module.finrank ℤ N = 2) {m : N →+ ℤ}
  (hm : m ρ.primitiveGenerator = 0) (hprim : Function.Surjective m)

section NoetherianDomain

variable [CommRing k] [IsDomain k] [IsNoetherianRing k]

omit [Nonempty Φ.cones] in
private theorem comap_rayDivisorIdeal_eq_ker_orbitToRayChart :
    (Φ.rayDivisorIdeal k hΦ ρ).comap (Φ.affineChartι k ρ.toCone) =
      (ρ.orbitToRayChart (k := k) hdim hm hprim).ker := by
  rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop k hΦ ρ ρ.toCone le_rfl, Ray.ker_orbitToRayChart]

/-- The ray orbit as an open subscheme of its reduced ray divisor. -/
def Ray.orbitToComponent :
    Spec (.of (LaurentPolynomial k)) ⟶ (Φ.rayDivisorIdeal k hΦ ρ).subscheme :=
  IsClosedImmersion.lift (Φ.rayDivisorIdeal k hΦ ρ).subschemeι
    (ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone) (by
      rw [ker_subschemeι, Scheme.Hom.ker_comp,
        ← comap_rayDivisorIdeal_eq_ker_orbitToRayChart k ρ hΦ hdim hm hprim]
      exact le_map_comap _ _)

omit [Nonempty Φ.cones] in
/-- The ray orbit inclusion into the fan scheme factors through the ray divisor. -/
@[reassoc (attr := simp)]
theorem Ray.orbitToComponent_subschemeι :
    ρ.orbitToComponent k hΦ hdim hm hprim ≫ (Φ.rayDivisorIdeal k hΦ ρ).subschemeι =
      ρ.orbitToRayChart (k := k) hdim hm hprim ≫ Φ.affineChartι k ρ.toCone :=
  IsClosedImmersion.lift_fac _ _ _

instance Ray.isOpenImmersion_orbitToComponent :
    IsOpenImmersion (ρ.orbitToComponent k hΦ hdim hm hprim) :=
  MorphismProperty.of_isPullback
    (isPullback_of_isClosedImmersion (ρ.orbitToRayChart (k := k) hdim hm hprim)
      (Φ.rayDivisorIdeal k hΦ ρ).subschemeι _ (Φ.affineChartι k ρ.toCone)
      (ρ.orbitToComponent_subschemeι k hΦ hdim hm hprim).symm
      (by rw [ker_subschemeι, comap_rayDivisorIdeal_eq_ker_orbitToRayChart k ρ hΦ hdim hm hprim]))
    (Φ.isOpenImmersion_affineChartι k ρ.toCone)

/-- The ray orbit inclusion into the full boundary factors through the ray divisor. -/
@[reassoc (attr := simp)]
theorem Ray.orbitToComponent_rayDivisorToBoundary :
    ρ.orbitToComponent k hΦ hdim hm hprim ≫ ρ.rayDivisorToBoundary k hΦ =
      ρ.orbitToBoundary k hdim hm hprim := by
  rw [← cancel_mono (D).subschemeι]
  simp

/-- The open ray orbit is a morphism over the coefficient ring. -/
instance Ray.isOver_orbitToComponent :
    (ρ.orbitToComponent k hΦ hdim hm hprim).IsOver (Spec (.of k)) where
  comp_over := by
    rw [over_eq_subschemeι_comp, ← Category.assoc, ρ.orbitToComponent_subschemeι k,
      Category.assoc, comp_over, Ray.orbitToRayChart_def]
    exact comp_over (Spec.map (CommRingCat.ofHom
      (ρ.orbitCoordinateMap k hdim hm hprim).toRingHom)) (Spec (.of k))

/-- The binomial center on its own reduced ray divisor. -/
def Ray.binomialCenterOnComponent (c : kˣ) :
    Spec (.of k) ⟶ (Φ.rayDivisorIdeal k hΦ ρ).subscheme :=
  Spec.map (CommRingCat.ofHom (laurentEval ((-1 : kˣ) * c⁻¹)).toRingHom) ≫
    ρ.orbitToComponent k hΦ hdim hm hprim

omit [Nonempty Φ.cones] in
/-- In Laurent coordinates the center is evaluation at the root `-c⁻¹` of the binomial. -/
theorem Ray.binomialCenterOnComponent_eq (c : kˣ) :
    ρ.binomialCenterOnComponent k hΦ hdim hm hprim c =
      Spec.map (CommRingCat.ofHom (laurentEval ((-1 : kˣ) * c⁻¹)).toRingHom) ≫
        ρ.orbitToComponent k hΦ hdim hm hprim :=
  (rfl)

/-- The center on its ray component maps to the binomial center on the full boundary. -/
@[reassoc (attr := simp)]
theorem Ray.binomialCenterOnComponent_rayDivisorToBoundary (c : kˣ) :
    ρ.binomialCenterOnComponent k hΦ hdim hm hprim c ≫ ρ.rayDivisorToBoundary k hΦ =
      ρ.binomialCenterOnBoundary hdim hm hprim c := by
  rw [Ray.binomialCenterOnComponent_eq, Category.assoc, Ray.orbitToComponent_rayDivisorToBoundary]
  exact (ρ.binomialCenterOnBoundary_def hdim hm hprim c).symm

/-- The binomial center is a closed subscheme of its ray inside the toric boundary. -/
theorem Ray.ker_rayDivisorToBoundary_le_ker_binomialCenterOnBoundary (c : kˣ) :
    (ρ.rayDivisorToBoundary k hΦ).ker ≤ (ρ.binomialCenterOnBoundary hdim hm hprim c).ker := by
  rw [← ρ.binomialCenterOnComponent_rayDivisorToBoundary k hΦ hdim hm hprim c]
  exact Scheme.Hom.le_ker_comp _ _

/-- The binomial section splits the structure morphism of its ray divisor. -/
@[reassoc (attr := simp)]
theorem Ray.binomialCenterOnComponent_comp_structureMap (c : kˣ) :
    ρ.binomialCenterOnComponent k hΦ hdim hm hprim c ≫
      ((Φ.rayDivisorIdeal k hΦ ρ).subscheme ↘ Spec (.of k)) = 𝟙 _ := by
  rw [← comp_over (ρ.rayDivisorToBoundary k hΦ) (Spec (.of k)),
    ρ.binomialCenterOnComponent_rayDivisorToBoundary_assoc k,
    ρ.binomialCenterOnBoundary_comp_structureMap (k := k)]

private theorem smoothOfRelativeDimension_orbitToComponent :
    SmoothOfRelativeDimension 1
      (ρ.orbitToComponent k hΦ hdim hm hprim ≫
        (Φ.rayDivisorIdeal k hΦ ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k) := by
  rw [← ρ.rayDivisorToBoundary_subschemeι k hΦ, Category.assoc,
    ρ.orbitToComponent_rayDivisorToBoundary_assoc k hΦ hdim hm hprim]
  exact ρ.smoothOfRelativeDimension_orbitToBoundary k hdim hm hprim

private theorem isEffectiveCartier_ker_binomialCenterOnComponent (c : kˣ) :
    (ρ.binomialCenterOnComponent k hΦ hdim hm hprim c).ker.IsEffectiveCartier := by
  let j := ρ.orbitToComponent k hΦ hdim hm hprim
  let t := ρ.binomialCenterOnComponent k hΦ hdim hm hprim c
  let f := (Φ.rayDivisorIdeal k hΦ ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k
  have hf : t ≫ f = 𝟙 _ := ρ.binomialCenterOnComponent_comp_structureMap k hΦ hdim hm hprim c
  have : IsClosedImmersion t := t.isClosedImmersion_of_comp_eq_id hf
  have : SmoothOfRelativeDimension 1 (j ≫ f) :=
    smoothOfRelativeDimension_orbitToComponent k ρ hΦ hdim hm hprim
  apply Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id_of_isOpenImmersion t hf j
  simpa only [t, Ray.binomialCenterOnComponent, j, Scheme.Hom.comp_base, TopCat.coe_comp] using
    Set.range_comp_subset_range _ _

end NoetherianDomain

variable [Field k]

private theorem isRegularLocalRing_stalk_binomialCenterOnComponent (c : kˣ) :
    IsRegularLocalRing ((Φ.rayDivisorIdeal k hΦ ρ).subscheme.presheaf.stalk
      (ρ.binomialCenterOnComponent k hΦ hdim hm hprim c (IsLocalRing.closedPoint k))) := by
  let j := ρ.orbitToComponent k hΦ hdim hm hprim
  let f := j ≫ (Φ.rayDivisorIdeal k hΦ ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_orbitToComponent k ρ hΦ hdim
    hm hprim
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion j _).mpr
    (isRegularLocalRing_stalk_of_smooth f _)

private theorem binomialCenter_notMem_range_rayDivisorToBoundary {τ : Φ.Ray} (hne : ρ ≠ τ)
    (c : kˣ) :
    ρ.binomialCenterOnBoundary hdim hm hprim c (IsLocalRing.closedPoint k) ∉
      Set.range (τ.rayDivisorToBoundary k hΦ) := by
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
  have hdisj : a ⁻¹ᵁ (Φ.rayDivisorIdeal k hΦ τ).support.compl = ⊤ :=
    (comap_eq_top_iff _ _).mp (Φ.comap_rayDivisorIdeal_eq_top k hΦ τ ρ.toCone hle)
  have hpre (x : affineChart k Φ.lattice ρ.toCone.val) :
      x ∈ a ⁻¹ᵁ (Φ.rayDivisorIdeal k hΦ τ).support.compl := by
    rw [hdisj]
    trivial
  have hpt : ρ.binomialCenter hdim hm hprim c z ∈
      (Φ.rayDivisorIdeal k hΦ τ).support.compl := by
    rw [Ray.binomialCenter_def, Scheme.Hom.comp_apply]
    exact hpre _
  rintro ⟨q, hq⟩
  have heq := congrArg (fun x ↦ (D).subschemeι x) hq
  simp only [← Scheme.Hom.comp_apply, Ray.rayDivisorToBoundary_subschemeι] at heq
  have hcenter := congrArg (fun g : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦ g z)
    (ρ.binomialCenterOnBoundary_comp_subschemeι hdim hm hprim c)
  rw [Scheme.Hom.comp_apply] at hcenter
  have hqmem : (Φ.rayDivisorIdeal k hΦ τ).subschemeι q ∈
      ((Φ.rayDivisorIdeal k hΦ τ).support : Set (Φ.finiteFanScheme k)) :=
    (Φ.rayDivisorIdeal k hΦ τ).range_subschemeι ▸ Set.mem_range_self q
  exact hpt ((heq.trans hcenter) ▸ hqmem)

variable (c : kˣ) (τ : Φ.Ray)

local notation "center" => Ray.binomialCenterOnBoundary ρ hdim hm hprim c
local notation "z" => (IsLocalRing.closedPoint k : Spec (CommRingCat.of k))

/-- A binomial center lies on precisely the boundary component of its ray. -/
theorem Ray.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff :
    center z ∈ Set.range (τ.rayDivisorToBoundary k hΦ) ↔ ρ = τ := by
  refine ⟨fun h ↦ of_not_not (fun hn ↦
    binomialCenter_notMem_range_rayDivisorToBoundary k ρ hΦ hdim hm hprim hn c h), ?_⟩
  rintro rfl
  refine ⟨ρ.binomialCenterOnComponent k hΦ hdim hm hprim c z, ?_⟩
  rw [← Scheme.Hom.comp_apply (ρ.binomialCenterOnComponent k hΦ hdim hm hprim c)
    (ρ.rayDivisorToBoundary k hΦ) z,
    ρ.binomialCenterOnComponent_rayDivisorToBoundary k hΦ hdim hm hprim c]

/-- In the ambient toric surface a binomial center belongs exactly to its own ray divisor. -/
@[simp]
theorem Ray.binomialCenter_mem_support_rayDivisorIdeal_iff :
    ρ.binomialCenter hdim hm hprim c z ∈ (Φ.rayDivisorIdeal k hΦ τ).support ↔ ρ = τ := by
  let q : Spec (.of k) := z
  have h : (D).subschemeι (center q) = ρ.binomialCenter hdim hm hprim c q :=
    (Scheme.Hom.comp_apply (center) (D).subschemeι q).symm.trans
      (congrArg (fun f : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦ f q)
        (ρ.binomialCenterOnBoundary_comp_subschemeι hdim hm hprim c))
  have hrange : Set.range (τ.rayDivisorToBoundary k hΦ ≫ (D).subschemeι) =
      (D).subschemeι '' Set.range (τ.rayDivisorToBoundary k hΦ) := by
    rw [← Set.range_comp']
    exact congrArg Set.range (funext (Scheme.Hom.comp_apply (τ.rayDivisorToBoundary k hΦ)
      (D).subschemeι))
  rw [← SetLike.mem_coe, ← range_subschemeι, ← τ.rayDivisorToBoundary_subschemeι k hΦ, hrange,
    ← h, (D).subschemeι.isClosedEmbedding.injective.mem_set_image]
  exact ρ.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff k hΦ hdim hm hprim c τ

/-- A binomial point lies on its ray divisor away from the residual toric boundary. -/
theorem Ray.binomialCenter_mem_support_sdiff_colon :
    ρ.binomialCenter hdim hm hprim c (z : Spec (.of k)) ∈
      ((Φ.rayDivisorIdeal k hΦ ρ).support : Set (Φ.finiteFanScheme k)) \
        ((D).colon (Φ.rayDivisorIdeal k hΦ ρ)).support := by
  let j := Φ.affineChartι k ρ.toCone
  let C := Φ.rayDivisorIdeal k hΦ ρ
  have hDC : D ≤ C := toricBoundaryIdeal_le_rayDivisorIdeal k ρ hΦ
  have hC := Φ.isEffectiveCartier_rayDivisorIdeal k hΦ ρ
  have hcart : (C.comap j).IsEffectiveCartier := hC.comap j
  have heq : (D).comap j = C.comap j := by
    rw [comap_rayDivisorIdeal_eq_ker_orbitToRayChart k ρ hΦ hdim hm hprim]
    simpa only [ker_subschemeι] using
      ker_eq_comap_of_isPullback _ (ρ.isPullback_orbitToBoundary k hdim hm hprim) |>.symm
  have hres : ((D).colon C).comap j = ⊤ := by
    rw [comap_colon _ _ hC.locallyPrincipal hDC j hcart, heq, colon_self]
  constructor
  · exact (ρ.binomialCenter_mem_support_rayDivisorIdeal_iff k hΦ hdim hm hprim c ρ).mpr rfl
  · have hx : ρ.binomialCenter hdim hm hprim c (z : Spec (.of k)) ∈ Set.range j := by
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
    (center).ker.comap (τ.rayDivisorToBoundary k hΦ) = ⊤ := by
  have hnot :=
    (ρ.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff k hΦ hdim hm hprim c τ).not.mpr
      hne
  rw [comap_eq_top_iff, ← Opens.coe_eq_univ, Scheme.Hom.coe_preimage, Closeds.coe_compl,
    Scheme.Hom.support_ker, (center).isClosedEmbedding.isClosed_range.closure_eq,
    Set.range_eq_singleton (f := center) (fun q ↦ congrArg center (Subsingleton.elim q z)),
    Set.eq_univ_iff_forall]
  exact fun q hq ↦ hnot ⟨q, hq⟩

/-- The ideal of a binomial center restricts to a Cartier ideal on every reduced ray
component. Away from the ray of the center the restricted ideal is the unit ideal. -/
theorem Ray.isEffectiveCartier_comap_ker_binomialCenterOnBoundary :
    ((center).ker.comap (τ.rayDivisorToBoundary k hΦ)).IsEffectiveCartier := by
  by_cases h : ρ = τ
  · subst τ
    have hcomp := ρ.binomialCenterOnComponent_rayDivisorToBoundary k hΦ hdim hm hprim c
    rw [← hcomp, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
    exact isEffectiveCartier_ker_binomialCenterOnComponent k ρ hΦ hdim hm hprim c
  · rw [ρ.comap_ker_binomialCenterOnBoundary_eq_top_of_ne k hΦ hdim hm hprim c τ h]
    exact isEffectiveCartier_top _

/-- A point on a reduced ray component above a binomial center has regular local ring. -/
theorem Ray.isRegularLocalRing_stalk_of_rayDivisorToBoundary_eq_binomialCenter
    (q : (Φ.rayDivisorIdeal k hΦ τ).subscheme) (hq : τ.rayDivisorToBoundary k hΦ q = center z) :
    IsRegularLocalRing ((Φ.rayDivisorIdeal k hΦ τ).subscheme.presheaf.stalk q) := by
  have h :=
    (ρ.binomialCenterOnBoundary_mem_range_rayDivisorToBoundary_iff k hΦ hdim hm hprim c τ).mp
      ⟨q, hq⟩
  subst τ
  let t := ρ.binomialCenterOnComponent k hΦ hdim hm hprim c
  have hEq : q = t z := by
    apply (ρ.rayDivisorToBoundary k hΦ).isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply t (ρ.rayDivisorToBoundary k hΦ) z,
      ρ.binomialCenterOnComponent_rayDivisorToBoundary k hΦ hdim hm hprim c]
    exact hq
  exact hEq ▸ isRegularLocalRing_stalk_binomialCenterOnComponent k ρ hΦ hdim hm hprim c

end TauCeti.Toric.Fan
