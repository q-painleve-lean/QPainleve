/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.FunctionField
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import QPainleve.Geometry.Toric.Fan.Boundary.Ray.GenericPoint
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

import Mathlib.Algebra.BigOperators.Associated
import QPainleve.Geometry.Toric.BaseChange.Point.Basic
import QPainleve.Geometry.Toric.Fan.Adjacency
import QPainleve.Geometry.Toric.Fan.Boundary.Ray.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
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

/-- The reduced toric boundary is locally of finite presentation over a Noetherian ring. -/
instance locallyOfFinitePresentation_toricBoundary [IsNoetherianRing R] [h₀ : Nonempty Φ.cones] :
    LocallyOfFinitePresentation ((Φ.toricBoundaryIdeal R h₀).subscheme ↘ Spec (.of R)) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over R]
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

/-- If two ray divisors have no common cone, their scheme-theoretic intersection is empty. -/
theorem sup_rayDivisorIdeal_eq_top (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ τ : Φ.Ray}
    (h : ¬ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) :
    Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ = ⊤ := by
  apply ext_of_comap_openCover (Φ.affineChartOpenCover R)
  intro σ
  rw [comap_top]
  change (Φ.rayDivisorIdeal R hΦ ρ ⊔ Φ.rayDivisorIdeal R hΦ τ).comap (Φ.affineChartι R σ) = ⊤
  rcases not_and_or.mp (fun hh ↦ h ⟨σ, hh⟩) with hρ | hτ
  · simp [Φ.comap_rayDivisorIdeal_eq_top R hΦ ρ σ hρ]
  · simp [Φ.comap_rayDivisorIdeal_eq_top R hΦ τ σ hτ]

section Intersection

variable (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k]
  (Ω : Fan i) (hreg : Ω.IsRegular) (hN : Module.finrank ℤ N = 2) {α β : Ω.Ray}

include hreg hN in
private theorem eq_cone_of_two_rays (hne : α ≠ β) {σ σ' : Ω.cones}
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ)
    (hα' : α.toCone ≤ σ') (hβ' : β.toCone ≤ σ') : σ = σ' := by
  exact Subtype.ext ((cone_eq_sup_of_ray_ne_of_le hreg hN hne hα hβ).trans
    (cone_eq_sup_of_ray_ne_of_le hreg hN hne hα' hβ').symm)

include hN in
private theorem comap_sup_rayDivisorIdeal_eq_ker (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    (Ω.rayDivisorIdeal k hreg α ⊔ Ω.rayDivisorIdeal k hreg β).comap (Ω.affineChartι k σ) =
      (Spec.map (CommRingCat.ofHom
        (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) k).toRingHom)).ker := by
  classical
  let r := α.toToricRay Ω σ hα
  let t := β.toToricRay Ω σ hβ
  have hpair : ({r, t} : Set (ToricRay σ.val)) = Set.univ :=
    Ω.toricRays_eq_pair ((isRegular_iff.1 hreg) _ σ.property) hN hne hα hβ
  have hcard : Nat.card (ToricRay σ.val) = Module.finrank ℤ N :=
    (Ω.card_toricRay_eq_two_of_ray_ne_of_le hreg hN hne hα hβ).trans hN.symm
  let I := fun r ↦ rayChartIdeal Ω.lattice (Ω.isToricCone σ.property) r k
  have hsup : (⨆ u, I u) = I r ⊔ I t := by
    rw [← iSup_pair, hpair]
    simp
  rw [comap_sup, Ω.comap_rayDivisorIdeal_eq_ofIdealTop k hreg α σ hα,
    Ω.comap_rayDivisorIdeal_eq_ofIdealTop k hreg β σ hβ, Scheme.Hom.ker_Spec_map]
  let f := (Scheme.ΓSpecIso (.of (affineChartRing k Ω.lattice σ.val))).inv.hom
  let e := (equivOfIsAffine (X := affineChart k Ω.lattice σ.val)).symm.toOrderIso
  -- On the affine chart, ideals of global sections compute ideal sheaves and their sup.
  change e ((I r).map f) ⊔ e ((I t).map f) =
    e ((RingHom.ker (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) k).toRingHom).map f)
  rw [← e.map_sup, ← Ideal.map_sup, ← hsup,
    iSup_rayChartIdeal_eq_ker_facePointAlgebraHom k Ω.lattice _
      (isRegular_iff.1 hreg _ σ.property) hcard]

include hN in
/-- The scheme-theoretic intersection of distinct ray divisors in a common cone is the
distinguished section of that cone. -/
theorem sup_rayDivisorIdeal_eq_ker_distinguishedSection (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    Ω.rayDivisorIdeal k hreg α ⊔ Ω.rayDivisorIdeal k hreg β =
      (Ω.distinguishedSection (R := k) σ).ker := by
  rw [Ω.distinguishedSection_def (R := k)]
  let J := Ω.rayDivisorIdeal k hreg α ⊔ Ω.rayDivisorIdeal k hreg β
  let j := Ω.affineChartι k σ
  have hsupport : (J.support : Set (Ω.finiteFanScheme k)) ⊆ Set.range j := by
    intro x hx
    obtain ⟨σ', y, rfl⟩ := Ω.exists_affineChartι_apply_eq k x
    suffices σ' = σ by subst σ'; exact ⟨y, rfl⟩
    have hy : y ∈ (J.comap (Ω.affineChartι k σ')).support := by
      rwa [support_comap]
    by_contra hne'
    have hmiss : ¬ (α.toCone ≤ σ' ∧ β.toCone ≤ σ') :=
      fun hh ↦ hne' (eq_cone_of_two_rays Ω hreg hN hne hh.1 hh.2 hα hβ)
    rcases not_and_or.mp hmiss with h | h
    · simp only [J, comap_sup, Ω.comap_rayDivisorIdeal_eq_top k hreg α σ' h, top_sup_eq,
        support_top] at hy
      exact hy
    · simp only [J, comap_sup, Ω.comap_rayDivisorIdeal_eq_top k hreg β σ' h, sup_top_eq,
        support_top] at hy
      exact hy
  let f := IsOpenImmersion.lift j J.subschemeι (by rwa [range_subschemeι])
  have hf : f ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have hj : J = (J.comap j).map j := by
    rw [← J.ker_subschemeι, ← hf, Scheme.Hom.ker_comp, comap_map_of_isOpenImmersion]
  refine hj.trans ?_
  rw [comap_sup_rayDivisorIdeal_eq_ker k Ω hreg hN hne σ hα hβ, map_ker]

end Intersection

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
    let r := ρ.toToricRay Φ σ h
    let g := (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).commRingCatIsoToRingEquiv
    let e := g.trans (affineChartRingEquivMvPolynomial Φ.lattice hσ hb R).toRingEquiv
    refine ⟨e.symm (_root_.MvPolynomial.X r), (TauCeti.isSMulRegular_map_iff e.symm _).mpr
      _root_.MvPolynomial.isRegular_X.isSMulRegular, ?_⟩
    rw [Φ.comap_rayDivisorIdeal_eq_ofIdealTop R hΦ ρ σ h,
      map_rayChartIdeal_eq_span_chartVariable _ _ _ hb R]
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
    rw [map_rayChartIdeal_eq_span_chartVariable _ _ _ hb R]
    exact E.apply_symm_apply _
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
