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
@[simp]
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
  let X := affineChart R Φ.lattice σ.val
  let J := (D).comap j
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have hxRange : x ∈ Set.range (Limits.pullback.snd j (D).subschemeι) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨y, hy⟩
  obtain ⟨z, hz⟩ := hxRange
  let e := (D).comapIso j
  let t := e.inv z
  have : IsOpenImmersion (J.subschemeCover.f U) := J.subschemeCover.map_prop U
  have ht : t ∈ Set.range (J.subschemeCover.f U) := by
    rw [← Scheme.Hom.coe_opensRange, J.opensRange_subschemeCover_map]
    exact (J.subschemeι.mem_preimage).mpr (Opens.mem_top _)
  obtain ⟨a, ha⟩ := ht
  let g := J.subschemeCover.f U ≫ e.hom ≫ Limits.pullback.snd j (D).subschemeι
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (_ ≫ _ ≫ _))
  have hg : g a = x := by
    calc
      g a = (e.inv ≫ e.hom ≫ Limits.pullback.snd j (D).subschemeι) z := by
        simp only [g, Scheme.Hom.comp_apply, ha, t]
      _ = x := by rw [Iso.inv_hom_id_assoc, hz]
  let hσ := Φ.isToricCone σ.property
  let I := rayChartIdeal Φ.lattice hσ (ρ.toToricRay Φ σ hρ) R
  let γ := (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).commRingCatIsoToRingEquiv
  have hI : J.ideal U = I.map γ.symm.toRingHom := by
    change (equivOfIsAffine (X := X)) ((D).comap j) = _
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ hρ]
    exact (equivOfIsAffine (X := X)).apply_symm_apply _
  have := ((isRegular_iff.mp hΦ) σ.val σ.property).isRegularRing_quotient_rayChartIdeal
    Φ.lattice hσ (ρ.toToricRay Φ σ hρ) R
  have : IsRegularRing (J.subschemeCover.X U) := by
    change IsRegularRing (Γ(X, U) ⧸ J.ideal U)
    exact IsRegularRing.of_ringEquiv (Ideal.quotientEquiv I (J.ideal U) γ.symm hI)
  exact hg ▸ (isRegularLocalRing_stalk_iff_of_isOpenImmersion g a).mpr inferInstance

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
    let e := affineChartSectionsEquivMvPolynomial Φ.lattice hσ hb R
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
@[simp]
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
