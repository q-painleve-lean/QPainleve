/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import QPainleve.Geometry.Toric.Fan.Boundary.Basic
public import QPainleve.Geometry.Toric.Fan.Point
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import QPainleve.AlgebraicGeometry.CartierDivisor.Support
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.Stalk
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.BaseChange.FiniteType
import QPainleve.Geometry.Toric.Fan.Picard.Basic
import QPainleve.Geometry.Toric.Fan.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Ideal sheaves of toric boundary divisors

A ray divisor is the reduced closure of its codimension-one point in the fan scheme.
On a chart containing the ray it is cut out by the ray ideal. On the other charts
its ideal is the unit ideal. The ray divisor is regular, and it is proper over `ℂ` when
the fan scheme is proper. This is the scheme-theoretic chart description of
the invariant divisors in Fulton, *Introduction to Toric Varieties*, §3.1.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Multiplicative
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (isRegularLocalRing_stalk_iff_of_isOpenImmersion
  isRegularLocalRing_stalk_of_smooth)

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) (hΦ : Φ.IsRegular)

/-- The reduced closure of the codimension-one point belonging to a ray. -/
def rayBoundaryIdeal (ρ : Φ.Ray) : Φ.algebraicRealization.IdealSheafData :=
  vanishingIdeal ⟨closure {((Φ.rayBoundaryPoint hΦ ρ).val)}, isClosed_closure⟩

/-- The ray ideal sheaf is the vanishing ideal of the closure of the ray point. -/
theorem rayBoundaryIdeal_def (ρ : Φ.Ray) :
    Φ.rayBoundaryIdeal hΦ ρ = vanishingIdeal
      ⟨closure {((Φ.rayBoundaryPoint hΦ ρ).val)}, isClosed_closure⟩ :=
  (rfl)

/-- The reduced ray divisor is integral. -/
instance isIntegral_rayBoundary (ρ : Φ.Ray) :
    IsIntegral (Φ.rayBoundaryIdeal hΦ ρ).subscheme := by
  rw [Φ.rayBoundaryIdeal_def]
  infer_instance

/-- A ray divisor in a proper toric variety is proper over `ℂ`. -/
instance isProper_rayBoundary {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} (hΦ : Φ.IsRegular) (ρ : Φ.Ray)
    [IsProper (Φ.algebraicRealization ↘ Spec (.of ℂ))] :
    IsProper ((Φ.rayBoundaryIdeal hΦ ρ).subscheme ↘ Spec (.of ℂ)) := by
  rw [over_eq_subschemeι_comp]
  infer_instance

/-- The boundary ideal of a ray in a regular fan defines an effective Cartier divisor. -/
theorem isEffectiveCartier_rayBoundaryIdeal (ρ : Φ.Ray) :
    (Φ.rayBoundaryIdeal hΦ ρ).IsEffectiveCartier := by
  have : Nonempty Φ.cones := ⟨ρ.toCone⟩
  have := Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
  rw [rayBoundaryIdeal_def]
  exact isEffectiveCartier_vanishingIdeal_closure_singleton (Φ.rayBoundaryPoint hΦ ρ).property

/-- When the reduced toric boundary is effective Cartier, its ideal is the
product of the prime ray ideals. -/
theorem boundaryIdeal_eq_prod_rayBoundaryIdeal [Nonempty Φ.cones] [Fintype Φ.Ray]
    (hD : (Φ.boundaryIdeal inferInstance).IsEffectiveCartier) :
    Φ.boundaryIdeal inferInstance = ∏ ρ : Φ.Ray, Φ.rayBoundaryIdeal hΦ ρ := by
  let X := Φ.algebraicRealization
  let D := Φ.boundaryIdeal inferInstance
  have : IsReduced D.subscheme := by
    dsimp only [D]
    rw [boundaryIdeal_def]
    infer_instance
  have := Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
  let p := (⟨Φ.rayBoundaryPoint hΦ, Φ.rayBoundaryPoint_injective hΦ⟩ :
    Φ.Ray ↪ TauCeti.AlgebraicGeometry.CodimensionOnePoint X)
  let T := Finset.univ.map p
  have hT (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint X) :
      x ∈ T ↔ (x : X) ∈ D.support := by
    -- Express support as a set to use the description by the torus complement.
    change x ∈ T ↔ (x : X) ∈ ((Φ.boundaryIdeal inferInstance).support : Set X)
    rw [support_boundaryIdeal]
    simpa only [T, p, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Set.mem_compl_iff, Set.mem_range, Set.mem_ofPred_eq] using
      Set.ext_iff.mp (Φ.range_rayBoundaryPoint hΦ inferInstance) x
  simpa only [T, Finset.prod_map, p, Function.Embedding.coeFn_mk, ← rayBoundaryIdeal_def] using
    hD.eq_prod_vanishingIdeal_of_isReduced T hT

/-- The support of the ray divisor is the closure of its generic point. -/
@[simp]
theorem coe_support_rayBoundaryIdeal (ρ : Φ.Ray) :
    ((Φ.rayBoundaryIdeal hΦ ρ).support : Set Φ.algebraicRealization) =
      closure {((Φ.rayBoundaryPoint hΦ ρ).val)} := by
  rw [rayBoundaryIdeal, coe_support_vanishingIdeal]
  rfl

/-- An automorphism preserves a ray divisor exactly when it fixes its generic point. -/
theorem comap_rayBoundaryIdeal_eq_iff (e : Φ.algebraicRealization ≅ Φ.algebraicRealization)
    (ρ : Φ.Ray) :
    (Φ.rayBoundaryIdeal hΦ ρ).comap e.hom = Φ.rayBoundaryIdeal hΦ ρ ↔
      e.hom (Φ.rayBoundaryPoint hΦ ρ).val = (Φ.rayBoundaryPoint hΦ ρ).val := by
  simpa only [rayBoundaryIdeal_def] using
    comap_vanishingIdeal_closure_singleton_eq_iff e (Φ.rayBoundaryPoint hΦ ρ).val

/-- On a chart not containing the ray, the boundary ideal is the unit ideal. -/
@[simp]
theorem comap_rayBoundaryIdeal_eq_top (ρ : Φ.Ray) (σ : Φ.cones) (h : ¬ ρ.toCone ≤ σ) :
    (Φ.rayBoundaryIdeal hΦ ρ).comap (Φ.affineToricChartι σ) = ⊤ :=
  comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range _
    (mt (Φ.rayBoundaryPoint_mem_range_affineToricChartι_iff hΦ ρ σ).mp h)

/-- On a chart containing a ray, the reduced boundary ideal is the ideal sheaf of
the prime generated by monomials positive on that ray. -/
theorem comap_rayBoundaryIdeal_eq_ofIdealTop (ρ : Φ.Ray) (σ : Φ.cones) (h : ρ.toCone ≤ σ) :
    (Φ.rayBoundaryIdeal hΦ ρ).comap (Φ.affineToricChartι σ) =
      ofIdealTop ((rayIdeal Φ.lattice (Φ.isToricCone σ.property) (ρ.toToricRay Φ σ h)).map
        (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.val))).inv.hom) := by
  let r := ρ.toToricRay Φ σ h
  have hr : Ray.ofToricRay Φ σ r = ρ := by
    simpa only [r, rayEquiv_apply, rayEquiv_symm_apply] using
      congrArg Subtype.val ((Φ.rayEquiv σ).symm_apply_apply ⟨ρ, h⟩)
  let hreg := isRegular_iff.1 hΦ _ σ.property
  let p : PrimeSpectrum (affineCoordinateRing Φ.lattice σ.val) :=
    (hreg.rayPoint Φ.lattice (Φ.isToricCone σ.property) r).val
  let x : Φ.affineToricChart σ := p
  have hp : (Φ.rayBoundaryPoint hΦ ρ).val = Φ.affineToricChartι σ x := by
    rw [← hr, Φ.rayBoundaryPoint_ofToricRay]
  rw [rayBoundaryIdeal_def, hp, comap_vanishingIdeal_closure_singleton_apply]
  have hpIdeal : p.asIdeal = rayIdeal Φ.lattice (Φ.isToricCone σ.property) r :=
    hreg.rayPoint_asIdeal Φ.lattice (Φ.isToricCone σ.property) r
  have hI := vanishingIdeal_closure_singleton_Spec
    (A := .of (affineCoordinateRing Φ.lattice σ.val)) p
  rw [hpIdeal] at hI
  exact hI

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (hΦ : Φ.IsRegular) (ρ : Φ.Ray)

local notation "D" => Φ.rayBoundaryIdeal hΦ ρ

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (hΦ : Φ.IsRegular) (ρ : Φ.Ray)

/-- A ray divisor in a proper toric scheme is proper over the coefficient field. -/
instance isProper_rayDivisor [IsProper (Φ.finiteFanSchemeToSpec k)] :
    IsProper ((Φ.rayDivisorIdeal k hΦ ρ).subscheme ↘ Spec (.of k)) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over k]
  infer_instance

local notation "D" => Φ.rayDivisorIdeal k hΦ ρ

private theorem isRegularLocalRing_stalk_rayBoundary (x : (D).subscheme) :
    IsRegularLocalRing ((D).subscheme.presheaf.stalk x) := by
  obtain ⟨σ, y, hy⟩ := Φ.exists_affineChartι_apply_eq k ((D).subschemeι x)
  let j := Φ.affineChartι k σ
  have hyD : y ∈ (((D).comap j).support : Set (affineChart k Φ.lattice σ.val)) := by
    rw [support_comap, Closeds.coe_preimage, Set.mem_preimage, hy, ← (D).range_subschemeι]
    exact Set.mem_range_self x
  have hρ : ρ.toCone ≤ σ := by
    by_contra h
    rw [Φ.comap_rayDivisorIdeal_eq_top k hΦ ρ σ h, support_top] at hyD
    exact hyD
  let hσ := Φ.isToricCone σ.property
  let I := rayChartIdeal Φ.lattice hσ (ρ.toToricRay Φ σ hρ) k
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective
    _ Ideal.Quotient.mk_surjective
  have hker : q.ker = (D).comap j := by
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop k hΦ ρ σ hρ, Scheme.Hom.ker_Spec_map]
    simp [I]
  let g := IsClosedImmersion.lift (D).subschemeι (q ≫ j) (by
    rw [ker_subschemeι, Scheme.Hom.ker_comp, hker]
    exact le_map_comap _ _)
  have hg : g ≫ (D).subschemeι = q ≫ j := IsClosedImmersion.lift_fac _ _ _
  have hpb := isPullback_of_isClosedImmersion q (D).subschemeι g j hg.symm
    (by rw [ker_subschemeι, hker])
  have : IsOpenImmersion g := MorphismProperty.of_isPullback hpb inferInstance
  have hyq : y ∈ Set.range q := by rwa [← hker, q.support_ker,
    q.isClosedEmbedding.isClosed_range.closure_eq] at hyD
  obtain ⟨z, hz⟩ := hyq
  have hx : g z = x := (D).subschemeι.isClosedEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply, hz, hy])
  have := ((isRegular_iff.mp hΦ) σ.val σ.property).isRegularRing_quotient_rayChartIdeal
    Φ.lattice hσ (ρ.toToricRay Φ σ hρ) k
  exact hx ▸ (isRegularLocalRing_stalk_iff_of_isOpenImmersion g z).mpr inferInstance

/-- The reduced component belonging to a ray of a regular fan is a regular scheme. -/
theorem isRegular_rayBoundary (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    TauCeti.AlgebraicGeometry.IsRegular (Φ.rayDivisorIdeal k hΦ ρ).subscheme := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Φ.rayDivisorIdeal k hΦ ρ).subschemeι
  exact ⟨isRegularLocalRing_stalk_rayBoundary k hΦ ρ⟩

local notation "p[" σ "]" =>
  Fan.distinguishedSection (R := k) _ σ (IsLocalRing.closedPoint k : Spec (CommRingCat.of k))

/-- A distinguished point lies on a ray divisor precisely when the ray is a face
of its cone. -/
theorem distinguishedPoint_mem_support_rayBoundaryIdeal_iff
    (σ : Φ.cones) (ρ : Φ.Ray) :
    p[σ] ∈ (Φ.rayDivisorIdeal k hΦ ρ).support ↔ ρ.toCone ≤ σ := by
  classical
  let j := Φ.affineChartι k σ
  let d := facePointAlgebraHom Φ.lattice (⊤ : σ.val.Face) k
  let x : affineChart k Φ.lattice σ.val :=
    PrimeSpectrum.comap d.toRingHom (IsLocalRing.closedPoint k)
  let z : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hd : p[σ] = j x :=
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ (Φ.finiteFanScheme k) ↦ f z)
      (Φ.distinguishedSection_def (R := k) σ)
  have hx : x ∈ ((Φ.rayDivisorIdeal k hΦ ρ).comap j).support ↔
      j x ∈ (Φ.rayDivisorIdeal k hΦ ρ).support := by
    rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage]
    rfl
  rw [hd, ← hx]
  by_cases h : ρ.toCone ≤ σ
  · rw [iff_true_intro h, Φ.comap_rayDivisorIdeal_eq_ofIdealTop k hΦ _ σ h]
    rw [← SetLike.mem_coe, coe_support_ofIdealTop, Spec_zeroLocus]
    let y : PrimeSpectrum (affineChartRing k Φ.lattice σ.val) := x
    -- Affine membership here is membership of the contracted prime in the zero locus.
    change (y ∈ PrimeSpectrum.zeroLocus _) ↔ True
    rw [iff_true, PrimeSpectrum.mem_zeroLocus, ← Ideal.coe_comap,
      Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (C := CommRingCat) _),
      SetLike.coe_subset_coe]
    -- At the distinguished point the contracted prime comes from the zero ideal of the field.
    change _ ≤ (PrimeSpectrum.comap d.toRingHom (IsLocalRing.closedPoint k)).asIdeal
    have hz : (IsLocalRing.closedPoint k).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    rw [PrimeSpectrum.comap_asIdeal, hz, ← RingHom.ker_eq_comap_bot]
    apply (rayChartIdeal_le_iff _ _ _ k _).mpr
    intro m hm
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe]
    exact facePointAlgebraHom_top_single_eq_zero_of_pos k _ _ _ _ _ hm
  · rw [iff_false_intro h, Φ.comap_rayDivisorIdeal_eq_top k hΦ ρ σ h, support_top]
    exact Iff.rfl

open Classical in
/-- The multiplicity of a ray divisor at a distinguished point is one for a ray
of the center cone and zero for any other ray. -/
theorem stalkOrder_rayBoundaryIdeal_distinguishedPoint
    (σ : Φ.cones) (ρ : Φ.Ray) :
    (Φ.rayDivisorIdeal k hΦ ρ).stalkOrder p[σ] = if ρ.toCone ≤ σ then 1 else 0 := by
  let p := p[σ]
  let J := Φ.rayDivisorIdeal k hΦ ρ
  have : SmoothOfRelativeDimension (Module.finrank ℤ N) (Φ.finiteFanSchemeToSpec k) :=
    Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec k hΦ
  have : Smooth (Φ.finiteFanSchemeToSpec k) :=
    SmoothOfRelativeDimension.smooth (Module.finrank ℤ N) _
  let : IsRegularLocalRing ((Φ.finiteFanScheme k).presheaf.stalk p) :=
    isRegularLocalRing_stalk_of_smooth (Φ.finiteFanSchemeToSpec k) p
  let : TauCeti.AlgebraicGeometry.IsRegular J.subscheme := Φ.isRegular_rayBoundary k hΦ ρ
  have hm := Φ.distinguishedPoint_mem_support_rayBoundaryIdeal_iff k hΦ σ ρ
  split_ifs with h
  · have hp : p ∈ (J.support : Set (Φ.finiteFanScheme k)) := hm.mpr h
    rw [← J.range_subschemeι] at hp
    obtain ⟨x, hx⟩ := hp
    have : IsRegularLocalRing ((Φ.finiteFanScheme k).presheaf.stalk (J.subschemeι x)) :=
      hx.symm ▸ inferInstanceAs (IsRegularLocalRing ((Φ.finiteFanScheme k).presheaf.stalk p))
    have hD := Φ.isEffectiveCartier_rayDivisorIdeal k hΦ ρ
    have horder := (hD.stalkOrder_eq_one_iff_isRegularLocalRing x).mpr inferInstance
    exact (congrArg J.stalkOrder hx).symm.trans horder
  · exact (J.stalkOrder_eq_zero_iff p).mpr (h ∘ hm.mp)

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- The comparison identifies the two codimension-one points of each ray. -/
theorem finiteFanSchemeComplexIso_hom_apply_rayBoundaryChartPoint
    (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    Φ.finiteFanSchemeComplexIso.hom (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val =
      (Φ.rayBoundaryPoint hΦ ρ).val := by
  let e := Φ.finiteFanSchemeComplexIso
  let σ := ρ.toCone
  let r := Ray.toToricRay Φ ρ σ le_rfl
  have hσ := isRegular_iff.mp hΦ σ.val σ.property
  have hpoint : e.inv (Φ.rayBoundaryPoint hΦ ρ).val =
      (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val := by
    rw [Φ.coe_rayBoundaryPoint]
    change (Φ.affineToricChartι σ ≫ Φ.finiteFanSchemeComplexIso.inv) _ = _
    rw [Φ.affineToricChartι_finiteFanSchemeComplexIso_inv, Scheme.Hom.comp_apply,
      affineToricSchemeIsoAddMonoidAlgebraSpec_hom_left,
      hσ.rayPoint_toMultiplicative Φ.lattice (Φ.isToricCone σ.property) r]
    rw [Φ.coe_rayBoundaryChartPoint (R := ℂ)]
  exact hpoint ▸ (Scheme.homeoOfIso e).apply_symm_apply _

/-- The comparison isomorphism identifies the reduced closures of the two ray points. -/
theorem comap_rayBoundaryIdeal_finiteFanSchemeComplexIso (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (Φ.rayBoundaryIdeal hΦ ρ).comap Φ.finiteFanSchemeComplexIso.hom =
      Φ.rayDivisorIdeal ℂ hΦ ρ := by
  let e := Φ.finiteFanSchemeComplexIso
  have he := Φ.finiteFanSchemeComplexIso_hom_apply_rayBoundaryChartPoint hΦ ρ
  rw [Φ.rayBoundaryIdeal_def, comap_vanishingIdeal_of_isOpenImmersion,
    Φ.rayDivisorIdeal_def ℂ]
  congr 1
  apply SetLike.coe_injective
  change e.hom ⁻¹' closure {(Φ.rayBoundaryPoint hΦ ρ).val} = _
  rw [e.hom.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage e.hom.continuous,
    ← he, ← Set.image_singleton, Set.preimage_image_eq _ e.hom.isOpenEmbedding.injective]
  rfl

open Classical in
/-- The order of a ray divisor at a distinguished point is preserved by the fan
scheme comparison. -/
theorem stalkOrder_rayBoundaryIdeal_distinguishedPoint_complexComparison
    (hΦ : Φ.IsRegular) (σ : Φ.cones) (ρ : Φ.Ray) :
    (Φ.rayBoundaryIdeal hΦ ρ).stalkOrder (Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ)) =
      if ρ.toCone ≤ σ then 1 else 0 := by
  let x := Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ)
  let e := Φ.finiteFanSchemeComplexIso
  have hx : e.hom x = Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) := by
    change (Φ.distinguishedSection (R := ℂ) σ ≫ e.hom) (IsLocalRing.closedPoint ℂ) = _
    rw [Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom]
  have : IsIso (e.hom.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion e.hom)).2 x
  rw [← hx, ← stalkOrder_comap_of_isIso_stalkMap,
    Φ.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso]
  exact Φ.stalkOrder_rayBoundaryIdeal_distinguishedPoint ℂ hΦ σ ρ

/-- Incidence at a distinguished point is preserved by the fan scheme comparison. -/
theorem distinguishedPoint_mem_support_rayBoundaryIdeal_iff_complexComparison
    (hΦ : Φ.IsRegular) (σ : Φ.cones) (ρ : Φ.Ray) :
    Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) ∈ (Φ.rayBoundaryIdeal hΦ ρ).support ↔
      ρ.toCone ≤ σ := by
  have h := Φ.distinguishedPoint_mem_support_rayBoundaryIdeal_iff ℂ hΦ σ ρ
  rw [← Φ.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso hΦ ρ, ← SetLike.mem_coe,
    support_comap, Closeds.coe_preimage, Set.mem_preimage] at h
  have hx : Φ.finiteFanSchemeComplexIso.hom
      (Φ.distinguishedSection (R := ℂ) σ (IsLocalRing.closedPoint ℂ)) =
        Φ.distinguishedPointHom σ (IsLocalRing.closedPoint ℂ) := by
    change (Φ.distinguishedSection (R := ℂ) σ ≫ Φ.finiteFanSchemeComplexIso.hom)
      (IsLocalRing.closedPoint ℂ) = _
    rw [Φ.distinguishedSection_comp_finiteFanSchemeComplexIso_hom]
  rwa [hx] at h

private theorem exists_rayDivisorSubschemeComplexIso (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    ∃ e : (Φ.rayDivisorIdeal ℂ hΦ ρ).subscheme ≅ (Φ.rayBoundaryIdeal hΦ ρ).subscheme,
      e.hom ≫ (Φ.rayBoundaryIdeal hΦ ρ).subschemeι =
        (Φ.rayDivisorIdeal ℂ hΦ ρ).subschemeι ≫ Φ.finiteFanSchemeComplexIso.hom :=
  (Φ.rayBoundaryIdeal hΦ ρ).exists_iso_of_comap_eq_ker Φ.finiteFanSchemeComplexIso
    (Φ.rayDivisorIdeal ℂ hΦ ρ).subschemeι (by
      rw [Φ.comap_rayBoundaryIdeal_finiteFanSchemeComplexIso, ker_subschemeι])

/-- The comparison of whole fan schemes restricts to the corresponding ray divisors. -/
def rayDivisorSubschemeComplexIso (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (Φ.rayDivisorIdeal ℂ hΦ ρ).subscheme ≅ (Φ.rayBoundaryIdeal hΦ ρ).subscheme :=
  (Φ.exists_rayDivisorSubschemeComplexIso hΦ ρ).choose

/-- The ray divisor comparison commutes with the embeddings into the two fan schemes. -/
@[reassoc]
theorem rayDivisorSubschemeComplexIso_hom_subschemeι (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (Φ.rayDivisorSubschemeComplexIso hΦ ρ).hom ≫ (Φ.rayBoundaryIdeal hΦ ρ).subschemeι =
      (Φ.rayDivisorIdeal ℂ hΦ ρ).subschemeι ≫ Φ.finiteFanSchemeComplexIso.hom :=
  (Φ.exists_rayDivisorSubschemeComplexIso hΦ ρ).choose_spec

instance isOver_rayDivisorSubschemeComplexIso_hom (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (Φ.rayDivisorSubschemeComplexIso hΦ ρ).hom.IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [over_eq_subschemeι_comp, over_eq_subschemeι_comp, ← Category.assoc,
      Φ.rayDivisorSubschemeComplexIso_hom_subschemeι, Category.assoc,
      Φ.algebraicRealization_over, Φ.finiteFanScheme_over ℂ,
      Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap]

end TauCeti.Toric.Fan
