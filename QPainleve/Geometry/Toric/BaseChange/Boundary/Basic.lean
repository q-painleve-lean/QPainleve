/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.FunctionField
public import QPainleve.Geometry.Toric.Fan.Boundary.Ray.GenericPoint
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

import Mathlib.Algebra.BigOperators.Associated
import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Boundary ideals of toric schemes

The toric boundary is the reduced complement of the zero-cone chart.
For a regular fan over a Noetherian domain its ray divisors are the reduced
closures of the corresponding codimension-one points.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Multiplicative
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-- The reduced closed complement of the zero-cone chart. -/
def toricBoundaryIdeal (h₀ : Nonempty Φ.cones) : (Φ.finiteFanScheme R).IdealSheafData :=
  let σ : Φ.cones := ⟨⊥, Φ.bot_mem h₀.some.property⟩
  vanishingIdeal ⟨(Set.range (Φ.affineChartι R σ))ᶜ,
    (Φ.affineChartι R σ).isOpenEmbedding.isOpen_range.isClosed_compl⟩

/-- The boundary ideal is the vanishing ideal of the complement of the zero-cone chart. -/
theorem toricBoundaryIdeal_def (h₀ : Nonempty Φ.cones) :
    let σ : Φ.cones := ⟨⊥, Φ.bot_mem h₀.some.property⟩
    Φ.toricBoundaryIdeal R h₀ = vanishingIdeal ⟨(Set.range (Φ.affineChartι R σ))ᶜ,
      (Φ.affineChartι R σ).isOpenEmbedding.isOpen_range.isClosed_compl⟩ :=
  (rfl)

/-- The support of the boundary is the complement of the dense torus. -/
@[simp]
theorem support_toricBoundaryIdeal (h₀ : Nonempty Φ.cones) :
    ((Φ.toricBoundaryIdeal R h₀).support : Set (Φ.finiteFanScheme R)) =
      (Set.range (Φ.affineChartι R ⟨⊥, Φ.bot_mem h₀.some.property⟩))ᶜ := by
  rw [toricBoundaryIdeal, coe_support_vanishingIdeal]
  rfl

/-- The reduced toric boundary is a reduced closed subscheme. -/
instance isReduced_toricBoundary (h₀ : Nonempty Φ.cones) :
    IsReduced (Φ.toricBoundaryIdeal R h₀).subscheme := by
  rw [toricBoundaryIdeal]
  dsimp only
  infer_instance

/-- A nonzero cone's distinguished section over a field lies in the toric boundary. -/
theorem toricBoundaryIdeal_le_ker_distinguishedSection (k : Type u) [Field k]
    (σ : Φ.cones) (h₀ : σ.val ≠ ⊥) :
    Φ.toricBoundaryIdeal k ⟨σ⟩ ≤ (Φ.distinguishedSection (R := k) σ).ker := by
  rw [toricBoundaryIdeal_def]
  apply vanishingIdeal_le_ker_of_range_subset
  rintro _ ⟨x, rfl⟩ hx
  have hle := (Φ.distinguishedSection_mem_range_affineChartι_iff (R := k) σ
    ⟨⊥, Φ.bot_mem σ.property⟩ x).mp hx
  exact h₀ (le_bot_iff.mp hle)

/-- On a regular two-ray chart, the complement of the other ray divisor lies in the
chart of the first ray. -/
theorem mem_range_rayChart_of_not_mem_otherRayIdeal (σ : Φ.cones)
    (hΦ : Φ.IsRegular) (hc : Nat.card (ToricRay σ.val) = 2)
    {r t : ToricRay σ.val} (hrt : r ≠ t) (y : affineChart R Φ.lattice σ.val)
    (hy : ¬ rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) t R ≤ y.asIdeal) :
    Φ.affineChartι R σ y ∈ Set.range (Φ.affineChartι R (Ray.ofToricRay Φ σ r).toCone) := by
  let hreg := isRegular_iff.mp hΦ σ.val σ.property
  let hσ := hreg.toIsToricCone
  obtain ⟨l, b, hb⟩ := hreg.exists_basis_sum
  let m := dualSemigroupCoord Φ.lattice hσ hb (Sum.inl t)
  let F : σ.val.Face := ⟨_, PointedCone.isFaceOf_inf_ker
    ((mem_dualSemigroup Φ.lattice m).mp m.property)⟩
  have : Finite (ToricRay σ.val) := ToricRay.finite_of_fg hσ.fg
  have hall (u : ToricRay σ.val) : u = r ∨ u = t := by
    have hpair : ({r, t} : Set (ToricRay σ.val)) = Set.univ :=
      (Set.eq_univ_iff_ncard _).mpr ((Set.ncard_pair hrt).trans hc.symm)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hpair.ge (Set.mem_univ u)
  have hface : F = r.val := by
    apply (hreg.faceOrderIso Φ.lattice).injective
    rw [hreg.faceOrderIso_toricRay Φ.lattice]
    ext u
    rw [hreg.mem_faceOrderIso_iff, Set.mem_singleton_iff]
    -- In the chosen dual coordinates the face consists of the generators where m vanishes.
    change (i (primitiveGenerator Φ.lattice hσ u) ∈ σ.val ∧
      i (primitiveGenerator Φ.lattice hσ u) ∈ LinearMap.ker (Φ.lattice.realCharacter m)) ↔ u = r
    rw [and_iff_right (u.val.isFaceOf.le (primitiveGenerator_mem Φ.lattice hσ u)),
      LinearMap.mem_ker, Φ.lattice.realCharacter_apply, Int.cast_eq_zero,
      ← (hb u).eq_primitiveGenerator Φ.lattice hσ]
    rcases hall u with rfl | rfl
    · simp [m, hrt]
    · simp [m, hrt.symm]
  have hy' : y ∈ Set.range (faceAffineChartMap R Φ.lattice F.isFaceOf) := by
    rw [range_faceAffineChartMap R Φ.lattice hσ.fg m]
    let p : PrimeSpectrum (affineChartRing R Φ.lattice σ.val) := y
    -- The spectrum's basic open is written on the affine chart's point carrier.
    change p ∈ PrimeSpectrum.basicOpen (AddMonoidAlgebra.single m 1)
    rw [PrimeSpectrum.mem_basicOpen]
    simpa only [rayChartIdeal_eq_span_rayCoordinate Φ.lattice hσ t R hb,
      Ideal.span_singleton_le_iff_mem, m] using hy
  rw [hface] at hy'
  let τ : Φ.cones := ⟨r.toPointedCone, Φ.mem_of_isFaceOf σ.property r.val.isFaceOf⟩
  have hτ : (Ray.ofToricRay Φ σ r).toCone = τ :=
    Subtype.ext (Ray.toCone_ofToricRay Φ σ r)
  rw [hτ]
  obtain ⟨z, hz⟩ := hy'
  refine ⟨z, ?_⟩
  rw [← hz, ← Scheme.Hom.comp_apply]
  exact (congrArg (fun f : affineChart R Φ.lattice τ.val ⟶ (Φ.finiteFanScheme R) ↦ f z)
    (Φ.faceAffineChartMap_comp_affineChartι R (τ := τ) (σ := σ) r.val.isFaceOf)).symm

variable [IsDomain R] [IsNoetherianRing R] (hΦ : Φ.IsRegular)

/-- The reduced closure of the codimension-one point belonging to a ray. -/
def rayDivisorIdeal (ρ : Φ.Ray) : (Φ.finiteFanScheme R).IdealSheafData :=
  vanishingIdeal ⟨closure {((Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val)}, isClosed_closure⟩

/-- The ray ideal sheaf is the vanishing ideal of the closure of the ray point. -/
theorem rayDivisorIdeal_def (ρ : Φ.Ray) :
    Φ.rayDivisorIdeal R hΦ ρ = vanishingIdeal
      ⟨closure {((Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val)}, isClosed_closure⟩ :=
  (rfl)

/-- The reduced ray divisor is integral. -/
instance isIntegral_rayDivisor (ρ : Φ.Ray) :
    IsIntegral (Φ.rayDivisorIdeal R hΦ ρ).subscheme := by
  rw [Φ.rayDivisorIdeal_def R]
  infer_instance

/-- The support of the ray divisor is the closure of its generic point. -/
@[simp]
theorem coe_support_rayDivisorIdeal (ρ : Φ.Ray) :
    ((Φ.rayDivisorIdeal R hΦ ρ).support : Set (Φ.finiteFanScheme R)) =
      closure {((Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val)} := by
  rw [rayDivisorIdeal, coe_support_vanishingIdeal]
  rfl

/-- The support of the reduced toric boundary is the union of the ray closures. -/
theorem support_toricBoundaryIdeal_eq_iUnion_closure (h₀ : Nonempty Φ.cones) :
    ((Φ.toricBoundaryIdeal R h₀).support : Set (Φ.finiteFanScheme R)) =
      ⋃ ρ : Φ.Ray, closure {(Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val} := by
  rw [support_toricBoundaryIdeal]
  exact Φ.compl_range_zeroChart_eq_iUnion_closure hΦ (Φ.bot_mem h₀.some.property)

/-- An automorphism preserves a ray divisor exactly when it fixes its generic point. -/
theorem comap_rayDivisorIdeal_eq_iff (e : (Φ.finiteFanScheme R) ≅ (Φ.finiteFanScheme R))
    (ρ : Φ.Ray) :
    (Φ.rayDivisorIdeal R hΦ ρ).comap e.hom = Φ.rayDivisorIdeal R hΦ ρ ↔
      e.hom (Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val =
        (Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val := by
  simpa only [rayDivisorIdeal_def R] using
    comap_vanishingIdeal_closure_singleton_eq_iff e (Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val

/-- On a chart not containing the ray, the boundary ideal is the unit ideal. -/
@[simp]
theorem comap_rayDivisorIdeal_eq_top (ρ : Φ.Ray) (σ : Φ.cones) (h : ¬ ρ.toCone ≤ σ) :
    (Φ.rayDivisorIdeal R hΦ ρ).comap (Φ.affineChartι R σ) = ⊤ :=
  comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range _
    (mt (Φ.rayBoundaryChartPoint_mem_range_affineChartι_iff (R := R) hΦ ρ σ).mp h)

/-- On a chart containing a ray, the reduced boundary ideal is the ideal sheaf of
the prime generated by monomials positive on that ray. -/
theorem comap_rayDivisorIdeal_eq_ofIdealTop (ρ : Φ.Ray) (σ : Φ.cones) (h : ρ.toCone ≤ σ) :
    (Φ.rayDivisorIdeal R hΦ ρ).comap (Φ.affineChartι R σ) =
      ofIdealTop ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) (ρ.toToricRay Φ σ h) R).map
        (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).inv.hom) := by
  let r := ρ.toToricRay Φ σ h
  have hr : Ray.ofToricRay Φ σ r = ρ := by
    simpa only [r, rayEquiv_apply, rayEquiv_symm_apply] using
      congrArg Subtype.val ((Φ.rayEquiv σ).symm_apply_apply ⟨ρ, h⟩)
  let hreg := isRegular_iff.1 hΦ _ σ.property
  let p : PrimeSpectrum (affineChartRing R Φ.lattice σ.val) :=
    (hreg.rayChartPoint Φ.lattice (Φ.isToricCone σ.property) r R).val
  let x : affineChart R Φ.lattice σ.val := p
  have hp : (Φ.rayBoundaryChartPoint (R := R) hΦ ρ).val = Φ.affineChartι R σ x := by
    rw [← hr, Φ.rayBoundaryChartPoint_ofToricRay (R := R)]
  rw [rayDivisorIdeal_def R, hp, comap_vanishingIdeal_closure_singleton_apply]
  have hpIdeal : p.asIdeal = rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) r R :=
    hreg.rayChartPoint_asIdeal Φ.lattice (Φ.isToricCone σ.property) r R
  have hI := vanishingIdeal_closure_singleton_Spec
    (A := .of (affineChartRing R Φ.lattice σ.val)) p
  rw [hpIdeal] at hI
  exact hI

/-- The boundary ideal of a ray in a regular fan defines an effective Cartier divisor. -/
theorem isEffectiveCartier_rayDivisorIdeal (ρ : Φ.Ray) :
    (Φ.rayDivisorIdeal R hΦ ρ).IsEffectiveCartier := by
  classical
  apply (isEffectiveCartier_iff_exists_isOpenImmersion _).mpr
  intro x
  obtain ⟨σ, y, hy⟩ := Φ.exists_affineChartι_apply_eq R x
  refine ⟨_, inferInstance, Φ.affineChartι R σ, inferInstance, ⟨y, hy⟩, ?_⟩
  by_cases h : ρ.toCone ≤ σ
  · let hσ := Φ.isToricCone σ.property
    obtain ⟨l, b, hb⟩ := (isRegular_iff.mp hΦ _ σ.property).exists_basis_sum
    let a := AddMonoidAlgebra.single
      (dualSemigroupCoord Φ.lattice hσ hb (Sum.inl (ρ.toToricRay Φ σ h))) (1 : R)
    let e := (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).symm
      |>.commRingCatIsoToRingEquiv
    have : IsDomain (affineChartRing R Φ.lattice σ.val) := inferInstance
    refine ⟨e a, (TauCeti.isSMulRegular_map_iff e a).mpr
      (IsRegular.of_ne_zero (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero)).isSMulRegular, ?_⟩
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ h,
      rayChartIdeal_eq_span_rayCoordinate _ _ _ _ hb, Ideal.map_span, Set.image_singleton]
    rfl
  · exact ⟨1, IsSMulRegular.one _, by
      rw [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h, Ideal.span_singleton_one]
      simpa only [one_eq_top, Ideal.one_eq_top, equivOfIsAffine_symm_apply] using
        (map_one (equivOfIsAffine (X := affineChart R Φ.lattice σ.val)).symm).symm⟩

/-- On a cone chart, the product of the fan's ray divisors restricts to the product
of the chart's ray ideals, since every other ray contributes the unit ideal. -/
theorem comap_prod_rayDivisorIdeal [Fintype Φ.Ray] (σ : Φ.cones) [Fintype (ToricRay σ.val)] :
    (∏ ρ : Φ.Ray, Φ.rayDivisorIdeal R hΦ ρ).comap (Φ.affineChartι R σ) =
      ∏ r : ToricRay σ.val, ofIdealTop
        ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) r R).map
          (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).inv.hom) := by
  classical
  let I (ρ : Φ.Ray) := (Φ.rayDivisorIdeal R hΦ ρ).comap (Φ.affineChartι R σ)
  rw [comap_prod]
  change ∏ ρ, I ρ = _
  rw [← Finset.prod_filter_of_ne (p := fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)
    (fun ρ _ hne ↦ not_not.mp fun h ↦ hne (Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ h)),
    Finset.prod_subtype (p := fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ) (F := inferInstance) _ (by simp)]
  refine Fintype.prod_equiv (Φ.rayEquiv σ) _ _ fun ρ ↦ ?_
  rw [rayEquiv_apply]
  exact Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ ρ.property

private theorem radical_comap_prod_rayDivisorIdeal [Fintype Φ.Ray] (σ : Φ.cones) :
    let J := (∏ ρ : Φ.Ray, Φ.rayDivisorIdeal R hΦ ρ).comap (Φ.affineChartι R σ)
    J.radical = J := by
  classical
  let j := Φ.affineChartι R σ
  let hσ := Φ.isToricCone σ.property
  obtain ⟨l, b, hb⟩ := (isRegular_iff.mp hΦ _ σ.property).exists_basis_sum
  let g := (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).commRingCatIsoToRingEquiv
  let e := g.trans (affineChartRingEquivMvPolynomial Φ.lattice hσ hb R).toRingEquiv
  let : Fintype (ToricRay σ.val) := Fintype.ofEquiv _ (Φ.rayEquiv σ)
  let a := ∏ r : ToricRay σ.val, _root_.MvPolynomial.X
    (R := AddMonoidAlgebra R (Fin l →₀ ℤ)) r
  let E := (equivOfIsAffine (X := affineChart R Φ.lattice σ.val)).toRingEquiv
  have hprod :
      (∏ ρ : Φ.Ray, Φ.rayDivisorIdeal R hΦ ρ).comap j =
        ofIdealTop (Ideal.span {e.symm a}) := by
    rw [Φ.comap_prod_rayDivisorIdeal R hΦ σ]
    apply E.injective
    change E _ = E (E.symm _)
    rw [map_prod, E.apply_symm_apply]
    simp only [a, map_prod, ← Ideal.prod_span_singleton]
    apply Finset.prod_congr rfl
    intro r _
    rw [rayChartIdeal_eq_span_rayCoordinate _ _ _ _ hb, Ideal.map_span, Set.image_singleton]
    change E (E.symm _) = _
    rw [E.apply_symm_apply]
    congr 2
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    change affineChartRingEquivMvPolynomial Φ.lattice hσ hb R (g (g.symm _)) =
      _root_.MvPolynomial.X r
    rw [g.apply_symm_apply, affineChartRingEquivMvPolynomial_rayCoord]
  change ((∏ ρ, Φ.rayDivisorIdeal R hΦ ρ).comap j).radical = _
  rw [hprod]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [radical_ideal]
  change (E (E.symm _)).radical = E (E.symm _)
  rw [E.apply_symm_apply]
  -- Each variable dividing a power already divides the base. Pass to associates
  -- to combine these divisibilities for the distinct prime variables.
  have hrad : IsRadical a := by
    intro n g hg
    let X (r : ToricRay σ.val) := _root_.MvPolynomial.X
      (R := AddMonoidAlgebra R (Fin l →₀ ℤ)) r
    let v : ToricRay σ.val ↪ Associates _ :=
      ⟨fun r ↦ Associates.mk (X r), fun _ _ h ↦
        (_root_.MvPolynomial.X_dvd_X (R := AddMonoidAlgebra R (Fin l →₀ ℤ))).mp
          (Associates.mk_eq_mk_iff_associated.mp h).dvd⟩
    apply Associates.mk_dvd_mk.mp
    change Associates.mkMonoidHom a ∣ Associates.mk g
    rw [show a = ∏ r, X r from rfl, map_prod]
    change (∏ r, id (v r)) ∣ Associates.mk g
    rw [← Finset.prod_map Finset.univ v id]
    apply Finset.prod_primes_dvd
    · intro p hp
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hp
      exact Associates.prime_mk.mpr _root_.MvPolynomial.prime_X
    · intro p hp
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hp
      exact Associates.mk_dvd_mk.mpr (_root_.MvPolynomial.prime_X.dvd_of_dvd_pow
        ((Finset.dvd_prod_of_mem X (Finset.mem_univ r)).trans hg))
  apply (isRadical_iff_span_singleton.mp ?_).radical
  intro n f hf
  apply (map_dvd_iff e).mp
  rw [e.apply_symm_apply]
  exact hrad n (e f) (by simpa only [map_pow, e.apply_symm_apply] using map_dvd e hf)

/-- The reduced toric boundary of a regular fan is the product of its prime ray ideals. -/
theorem toricBoundaryIdeal_eq_prod_rayDivisorIdeal [Nonempty Φ.cones] [Fintype Φ.Ray] :
    Φ.toricBoundaryIdeal R inferInstance = ∏ ρ : Φ.Ray, Φ.rayDivisorIdeal R hΦ ρ := by
  let J := ∏ ρ : Φ.Ray, Φ.rayDivisorIdeal R hΦ ρ
  have hrad : J.radical = J := by
    apply ext_of_comap_openCover (Φ.affineChartOpenCover R)
    intro (σ : Φ.cones)
    exact (radical_comap_of_isOpenImmersion J (Φ.affineChartι R σ)).symm.trans
      (Φ.radical_comap_prod_rayDivisorIdeal R hΦ σ)
  have hs : (Φ.toricBoundaryIdeal R inferInstance).support = J.support := by
    apply SetLike.coe_injective
    rw [Φ.support_toricBoundaryIdeal_eq_iUnion_closure R hΦ,
      coe_support_prod]
    simp only [coe_support_rayDivisorIdeal]
  change _ = J
  rw [← hrad, ← vanishingIdeal_support, ← hs, vanishingIdeal_support]
  exact ((isReduced_subscheme_iff_radical_eq _).mp inferInstance).symm

include hΦ in
/-- The reduced toric boundary of a nonempty regular fan is effective Cartier. -/
theorem isEffectiveCartier_toricBoundaryIdeal [Nonempty Φ.cones] :
    (Φ.toricBoundaryIdeal R inferInstance).IsEffectiveCartier := by
  classical
  let := Fintype.ofFinite Φ.Ray
  rw [Φ.toricBoundaryIdeal_eq_prod_rayDivisorIdeal R hΦ]
  exact TauCeti.isEffectiveCartier_prod fun ρ _ ↦ Φ.isEffectiveCartier_rayDivisorIdeal R hΦ ρ

end TauCeti.Toric.Fan
