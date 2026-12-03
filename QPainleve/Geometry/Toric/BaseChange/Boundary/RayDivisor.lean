/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Over
public import QPainleve.Geometry.Toric.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import QPainleve.Algebra.MvPolynomial.LocalOrder
import QPainleve.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# Ray divisors of regular fans

On each regular affine chart containing its ray, a ray divisor is cut out by a polynomial
coordinate. Its order at a distinguished section records whether the cone contains the ray.
Over a regular base domain every such divisor is a regular scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Multiplicative
open Scheme.IdealSheafData TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

section Domain

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (Φ : Fan i) (hΦ : Φ.IsRegular)

/-- The image of any point of the base under the distinguished section of a cone lies on
a ray divisor exactly when the ray is a face of the cone. -/
theorem distinguishedPoint_mem_support_rayDivisor_iff
    (σ : Φ.cones) (ρ : Φ.Ray) (p : Spec (.of R)) :
    Φ.distinguishedSection (R := R) σ p ∈ (Φ.rayDivisorIdeal R hΦ ρ).support ↔ ρ.toCone ≤ σ := by
  classical
  let j := Φ.affineChartι R σ
  let d := facePointAlgebraHom Φ.lattice (⊤ : σ.val.Face) R
  let x : affineChart R Φ.lattice σ.val :=
    PrimeSpectrum.comap d.toRingHom p
  have hd : Φ.distinguishedSection (R := R) σ p = j x :=
    congrArg (fun f : Spec (CommRingCat.of R) ⟶ (Φ.finiteFanScheme R) ↦ f p)
      (Φ.distinguishedSection_def (R := R) σ)
  have hx : x ∈ ((Φ.rayDivisorIdeal R hΦ ρ).comap j).support ↔
      j x ∈ (Φ.rayDivisorIdeal R hΦ ρ).support := by
    rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage]
    rfl
  rw [hd, ← hx]
  by_cases h : ρ.toCone ≤ σ
  · rw [iff_true_intro h, Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ _ σ h]
    rw [← SetLike.mem_coe, coe_support_ofIdealTop, Spec_zeroLocus]
    let y : PrimeSpectrum (affineChartRing R Φ.lattice σ.val) := x
    -- Affine membership here is membership of the contracted prime in the zero locus.
    change (y ∈ PrimeSpectrum.zeroLocus _) ↔ True
    rw [iff_true, PrimeSpectrum.mem_zeroLocus, ← Ideal.coe_comap,
      Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (C := CommRingCat) _),
      SetLike.coe_subset_coe]
    let z : PrimeSpectrum R := p
    change _ ≤ Ideal.comap d.toRingHom z.asIdeal
    apply (rayChartIdeal_le_iff _ _ _ R _).mpr
    intro m hm
    change d _ ∈ z.asIdeal
    rw [facePointAlgebraHom_top_single_eq_zero_of_pos R _ _ _ _ _ hm]
    exact z.asIdeal.zero_mem
  · rw [iff_false_intro h, Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, support_top]
    exact Iff.rfl

end Domain

variable (R : Type u) [CommRing R] [IsDomain R] [IsRegularRing R] (hΦ : Φ.IsRegular) (ρ : Φ.Ray)

local notation "D" => Φ.rayDivisorIdeal R hΦ ρ

private theorem isRegularLocalRing_stalk_rayDivisor (x : (D).subscheme) :
    IsRegularLocalRing ((D).subscheme.presheaf.stalk x) := by
  obtain ⟨σ, y, hy⟩ := Φ.exists_affineChartι_apply_eq R ((D).subschemeι x)
  let j := Φ.affineChartι R σ
  have hyD : y ∈ (((D).comap j).support : Set (affineChart R Φ.lattice σ.val)) := by
    rw [support_comap, Closeds.coe_preimage, Set.mem_preimage, hy, ← (D).range_subschemeι]
    exact Set.mem_range_self x
  have hρ : ρ.toCone ≤ σ := by
    by_contra h
    rw [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, support_top] at hyD
    exact hyD
  let hσ := Φ.isToricCone σ.property
  let I := rayChartIdeal Φ.lattice hσ (ρ.toToricRay Φ σ hρ) R
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective
    _ Ideal.Quotient.mk_surjective
  have hker : q.ker = (D).comap j := by
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ hρ, Scheme.Hom.ker_Spec_map]
    simp [I]
  let e := asIso q.toImage ≪≫ eqToIso (congrArg subscheme hker) ≪≫ (D).comapIso j
  let g := e.hom ≫ Limits.pullback.snd j (D).subschemeι
  have hg : g ≫ (D).subschemeι = q ≫ j := by
    dsimp only [g, e, Iso.trans_hom, eqToIso.hom]
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
    simp only [Category.assoc, comapIso_hom_fst_assoc,
      ← eqToHom_naturality_assoc Scheme.IdealSheafData.subschemeι hker]
    simp
  have hyq : y ∈ Set.range q := by rwa [← hker, q.support_ker,
    q.isClosedEmbedding.isClosed_range.closure_eq] at hyD
  obtain ⟨z, hz⟩ := hyq
  have hx : g z = x := (D).subschemeι.isClosedEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply, hz, hy])
  have := ((isRegular_iff.mp hΦ) σ.val σ.property).isRegularRing_quotient_rayChartIdeal
    Φ.lattice hσ (ρ.toToricRay Φ σ hρ) R
  exact hx ▸ (isRegularLocalRing_stalk_iff_of_isOpenImmersion g z).mpr inferInstance

/-- Over a regular domain, every ray divisor of a regular fan is a regular scheme. -/
theorem isRegular_rayDivisor (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    TauCeti.AlgebraicGeometry.IsRegular (Φ.rayDivisorIdeal R hΦ ρ).subscheme := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Φ.rayDivisorIdeal R hΦ ρ).subschemeι
  exact ⟨isRegularLocalRing_stalk_rayDivisor R hΦ ρ⟩

/-- Every ray divisor of a regular fan has stalk order at most one at every point
over a Noetherian domain. On a regular cone chart its local equation is a polynomial variable. -/
theorem stalkOrder_rayDivisor_le_one (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) (p : Φ.finiteFanScheme R) :
    (Φ.rayDivisorIdeal R hΦ ρ).stalkOrder p ≤ 1 := by
  obtain ⟨σ, x, rfl⟩ := Φ.exists_affineChartι_apply_eq R p
  let j := Φ.affineChartι R σ
  rw [← stalkOrder_comap_of_isIso_stalkMap _ j]
  by_cases h : ρ.toCone ≤ σ
  · let hσ := Φ.isToricCone σ.property
    let r := ρ.toToricRay Φ σ h
    obtain ⟨l, b, hb⟩ := (isRegular_iff.mp hΦ _ σ.property).exists_basis_sum
    let g := (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).commRingCatIsoToRingEquiv
    let e := g.trans (affineChartRingEquivMvPolynomial Φ.lattice hσ hb R).toRingEquiv
    let X := affineChart R Φ.lattice σ.val
    let E := (equivOfIsAffine (X := X)).toRingEquiv
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ h,
      map_rayChartIdeal_eq_span_chartVariable _ _ _ hb R,
      stalkOrder_eq_orderAt _ ⟨⊤, isAffineOpen_top X⟩ x trivial]
    change (E (E.symm _)).orderAt _ ≤ 1
    rw [E.apply_symm_apply]
    exact _root_.MvPolynomial.orderAt_span_singleton_le_one_of_coordinate e _ r
      (e.apply_symm_apply _) _
  · rw [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, stalkOrder_top]
    exact bot_le

open Classical in
/-- Over a Noetherian domain a ray divisor has multiplicity one at each point of the
distinguished section of a cone containing the ray, and multiplicity zero otherwise. -/
theorem stalkOrder_rayDivisor_distinguishedPoint (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hΦ : Φ.IsRegular)
    (σ : Φ.cones) (ρ : Φ.Ray) (z : Spec (.of R)) :
    (Φ.rayDivisorIdeal R hΦ ρ).stalkOrder (Φ.distinguishedSection (R := R) σ z) =
      if ρ.toCone ≤ σ then 1 else 0 := by
  let p := Φ.distinguishedSection (R := R) σ z
  let J := Φ.rayDivisorIdeal R hΦ ρ
  have hm := Φ.distinguishedPoint_mem_support_rayDivisor_iff R hΦ σ ρ z
  split_ifs with h
  · exact (Φ.stalkOrder_rayDivisor_le_one R hΦ ρ p).antisymm
      ((J.one_le_stalkOrder_iff p).mpr (hm.mpr h))
  · exact (J.stalkOrder_eq_zero_iff p).mpr (h ∘ hm.mp)

end TauCeti.Toric.Fan
