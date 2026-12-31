/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Point.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Boundary.Strata

import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.Algebraic.Surface.Adjacency
import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Ray.GenericPoint
import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Ray.Ideal
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Boundary ideals of toric schemes

The support of the toric boundary is the complement of the zero-cone chart. Over a reduced
ring the boundary is reduced, so it is the vanishing ideal of this complement.
Over a Noetherian domain its ray divisors are the reduced closures of the corresponding
codimension-one points, and on a regular fan they are effective Cartier.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Multiplicative
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-- A point of an affine chart lies on the boundary exactly when some ray ideal vanishes there. -/
theorem mem_support_boundaryIdealSheaf_affineChartι_iff (σ : Φ.cones)
    (y : affineChart R Φ.lattice σ.val) :
    Φ.affineChartι R σ y ∈ (Φ.boundaryIdealSheaf R).support ↔
      ∃ ρ : ToricRay σ.val,
        rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ρ ≤ y.asIdeal := by
  have : Finite (ToricRay σ.val) := ToricRay.finite_of_fg (Φ.isToricCone σ.property).fg
  have := y.isPrime
  trans y ∈ ((Φ.boundaryIdealSheaf R).comap (Φ.affineChartι R σ)).support
  · rw [← SetLike.mem_coe, ← SetLike.mem_coe, support_comap]
    rfl
  rw [Φ.comap_affineChartι_boundaryIdealSheaf, ← SetLike.mem_coe, coe_support_ofIdealTop,
    Spec_zeroLocus, ← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (C := CommRingCat) _)]
  let := Fintype.ofFinite (ToricRay σ.val)
  rw [← Finset.inf_univ_eq_iInf]
  exact (Ideal.IsPrime.inf_le' ‹_›).trans (by simp)

/-- The support of the boundary is the complement of the dense torus. -/
@[simp]
theorem coe_support_boundaryIdealSheaf [h₀ : Nonempty Φ.cones] :
    ((Φ.boundaryIdealSheaf R).support : Set (Φ.finiteFanScheme R)) =
      (Set.range (Φ.affineChartι R ⟨⊥, Φ.bot_mem h₀.some.property⟩))ᶜ := by
  ext x
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  refine ⟨?_, fun hx ↦ (Φ.mem_support_boundaryIdealSheaf_affineChartι_iff R σ y).mpr
    (Φ.exists_rayChartIdeal_le_of_notMem_range R _ hx)⟩
  rintro hx ⟨z, hz⟩
  rw [← hz] at hx
  obtain ⟨ρ, -⟩ := (Φ.mem_support_boundaryIdealSheaf_affineChartι_iff R _ z).mp hx
  exact ToricRay.instIsEmptyBot.false ρ

/-- The toric boundary over a reduced ring is a reduced closed subscheme. -/
instance isReduced_toricBoundary [IsReduced R] :
    IsReduced (Φ.boundaryIdealSheaf R).subscheme := by
  rw [isReduced_subscheme_iff_radical_eq, boundaryIdealSheaf_def]
  refine le_antisymm (le_iInf fun ρ ↦ ?_) (le_radical _)
  have : IsReduced (Φ.rayIdealSheaf R ρ).subscheme := by
    rw [← boundaryStratum_singleton]
    infer_instance
  have hle : (⨅ ρ, Φ.rayIdealSheaf R ρ).radical ≤ (Φ.rayIdealSheaf R ρ).radical :=
    fun U ↦ Ideal.radical_mono (iInf_le (Φ.rayIdealSheaf R) ρ U)
  exact hle.trans_eq ((isReduced_subscheme_iff_radical_eq _).mp this)

/-- Over a reduced ring, the boundary ideal is the vanishing ideal of the complement of the
zero-cone chart. -/
theorem boundaryIdealSheaf_eq_vanishingIdeal [IsReduced R] [h₀ : Nonempty Φ.cones] :
    Φ.boundaryIdealSheaf R = vanishingIdeal
      ⟨(Set.range (Φ.affineChartι R ⟨⊥, Φ.bot_mem h₀.some.property⟩))ᶜ,
        (Φ.affineChartι R _).isOpenEmbedding.isOpen_range.isClosed_compl⟩ := by
  rw [← (isReduced_subscheme_iff_radical_eq _).mp (Φ.isReduced_toricBoundary R),
    ← vanishingIdeal_support]
  exact congrArg vanishingIdeal (Closeds.ext (Φ.coe_support_boundaryIdealSheaf R))

/-- The toric boundary is locally of finite presentation over a Noetherian ring. -/
instance locallyOfFinitePresentation_toricBoundary [IsNoetherianRing R] :
    LocallyOfFinitePresentation ((Φ.boundaryIdealSheaf R).subscheme ↘ Spec (.of R)) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over R]
  infer_instance

/-- A nonzero cone's distinguished section over a field lies in the toric boundary. -/
theorem boundaryIdealSheaf_le_ker_distinguishedSection (k : Type u) [Field k]
    (σ : Φ.cones) (h₀ : σ.val ≠ ⊥) :
    Φ.boundaryIdealSheaf k ≤ (Φ.distinguishedSection (R := k) σ).ker := by
  rw [Φ.boundaryIdealSheaf_eq_vanishingIdeal k (h₀ := ⟨σ⟩)]
  apply vanishingIdeal_le_ker_of_range_subset
  rintro _ ⟨x, rfl⟩ hx
  have hle := (Φ.distinguishedSection_mem_range_affineChartι_iff (R := k) σ
    ⟨⊥, Φ.bot_mem σ.property⟩ x).mp hx
  exact h₀ (le_bot_iff.mp hle)

/-- The ray divisor over a domain is integral. -/
instance isIntegral_rayDivisor [IsDomain R] (ρ : Φ.Ray) :
    IsIntegral (Φ.rayIdealSheaf R ρ).subscheme := by
  rw [← boundaryStratum_singleton]
  exact Φ.isIntegral_boundaryStratum_subscheme R ⟨ρ.toCone, by simp⟩

/-- A ray divisor in a proper toric scheme is proper over the base. -/
instance isProper_rayDivisor (ρ : Φ.Ray) [IsProper (Φ.finiteFanSchemeToSpec R)] :
    IsProper ((Φ.rayIdealSheaf R ρ).subscheme ↘ Spec (.of R)) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over R]
  infer_instance

section Domain

variable [IsDomain R] [IsNoetherianRing R]

/-- The support of the ray divisor is the closure of its generic point. -/
theorem coe_support_rayIdealSheaf (ρ : Φ.Ray) :
    ((Φ.rayIdealSheaf R ρ).support : Set (Φ.finiteFanScheme R)) =
      closure {(Φ.rayGenericPoint R ρ).val} :=
  congrArg _ (Φ.support_rayIdealSheaf R ρ)

/-- The support of the toric boundary is the union of the ray closures. -/
theorem coe_support_boundaryIdealSheaf_eq_iUnion_closure :
    ((Φ.boundaryIdealSheaf R).support : Set (Φ.finiteFanScheme R)) =
      ⋃ ρ : Φ.Ray, closure {(Φ.rayGenericPoint R ρ).val} := by
  rcases isEmpty_or_nonempty Φ.cones with h₀ | h₀
  · have : IsEmpty (Φ.finiteFanScheme R) := ⟨fun x ↦
      h₀.false (Φ.exists_affineChartι_apply_eq R x).choose⟩
    exact Subsingleton.elim _ _
  rw [coe_support_boundaryIdealSheaf R Φ]
  exact Φ.compl_range_zeroChart_eq_iUnion_closure (Φ.bot_mem h₀.some.property)

/-- An automorphism preserves a ray divisor exactly when it fixes its generic point. -/
theorem comap_rayIdealSheaf_eq_iff (e : (Φ.finiteFanScheme R) ≅ (Φ.finiteFanScheme R)) (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).comap e.hom = Φ.rayIdealSheaf R ρ ↔
      e.hom (Φ.rayGenericPoint R ρ).val = (Φ.rayGenericPoint R ρ).val := by
  simpa only [rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint] using
    comap_vanishingIdeal_closure_singleton_eq_iff e (Φ.rayGenericPoint R ρ).val

end Domain

/-- If two ray divisors have no common cone, their scheme-theoretic intersection is empty. -/
theorem sup_rayIdealSheaf_eq_top {ρ τ : Φ.Ray} (h : ¬ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) :
    Φ.rayIdealSheaf R ρ ⊔ Φ.rayIdealSheaf R τ = ⊤ := by
  classical
  rw [← boundaryStratum_pair]
  by_contra hne
  obtain ⟨σ, hσ⟩ := Φ.exists_cone_of_boundaryStratum_ne_top R hne
  exact h ⟨σ, hσ ρ (by simp), hσ τ (by simp)⟩

section Intersection

variable (k : Type u) [CommRing k]
  (Ω : Fan i) (hreg : Ω.IsRegular) (hN : Module.finrank ℤ N = 2) {α β : Ω.Ray}

include hreg hN in
private theorem eq_cone_of_two_rays (hne : α ≠ β) {σ σ' : Ω.cones}
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ)
    (hα' : α.toCone ≤ σ') (hβ' : β.toCone ≤ σ') : σ = σ' := by
  exact Subtype.ext ((cone_eq_sup_of_ray_ne_of_le hreg hN hne hα hβ).trans
    (cone_eq_sup_of_ray_ne_of_le hreg hN hne hα' hβ').symm)

include hreg hN in
private theorem comap_sup_rayIdealSheaf_eq_ker (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    (Ω.rayIdealSheaf k α ⊔ Ω.rayIdealSheaf k β).comap (Ω.affineChartι k σ) =
      (Spec.map (CommRingCat.ofHom
        (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) k).toRingHom)).ker := by
  classical
  let r := α.toToricRay Ω σ hα
  let t := β.toToricRay Ω σ hβ
  have hpair : ({r, t} : Set (ToricRay σ.val)) = Set.univ :=
    Ω.toricRays_eq_pair ((isRegular_iff.1 hreg) _ σ.property) hN hne hα hβ
  have hcard : Nat.card (ToricRay σ.val) = Module.finrank ℤ N :=
    (Ω.card_toricRay_eq_two_of_ray_ne_of_le hreg hN hne hα hβ).trans hN.symm
  let I := fun r ↦ rayChartIdeal Ω.lattice (Ω.isToricCone σ.property) k r
  have hsup : (⨆ u, I u) = I r ⊔ I t := by
    rw [← iSup_pair, hpair]
    simp
  rw [comap_sup, Ω.comap_affineChartι_rayIdealSheaf_of_le k α σ hα,
    Ω.comap_affineChartι_rayIdealSheaf_of_le k β σ hβ, Scheme.Hom.ker_Spec_map]
  let f := (Scheme.ΓSpecIso (.of (affineChartRing k Ω.lattice σ.val))).inv.hom
  let e := (equivOfIsAffine (X := affineChart k Ω.lattice σ.val)).symm.toOrderIso
  -- On the affine chart, ideals of global sections compute ideal sheaves and their sup.
  change e ((I r).map f) ⊔ e ((I t).map f) =
    e ((RingHom.ker (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) k).toRingHom).map f)
  rw [← e.map_sup, ← Ideal.map_sup, ← hsup,
    iSup_rayChartIdeal_eq_ker_facePointAlgebraHom k Ω.lattice _
      (isRegular_iff.1 hreg _ σ.property) hcard]

include hreg hN in
/-- The scheme-theoretic intersection of distinct ray divisors in a common cone is the
distinguished section of that cone. -/
theorem sup_rayIdealSheaf_eq_ker_distinguishedSection (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    Ω.rayIdealSheaf k α ⊔ Ω.rayIdealSheaf k β =
      (Ω.distinguishedSection (R := k) σ).ker := by
  rw [Ω.distinguishedSection_def (R := k)]
  let J := Ω.rayIdealSheaf k α ⊔ Ω.rayIdealSheaf k β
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
    · simp only [J, comap_sup, Ω.comap_affineChartι_rayIdealSheaf_of_not_le k α σ' h, top_sup_eq,
        support_top] at hy
      exact hy
    · simp only [J, comap_sup, Ω.comap_affineChartι_rayIdealSheaf_of_not_le k β σ' h, sup_top_eq,
        support_top] at hy
      exact hy
  let f := IsOpenImmersion.lift j J.subschemeι (by rwa [range_subschemeι])
  have hf : f ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have hj : J = (J.comap j).map j := by
    rw [← J.ker_subschemeι, ← hf, Scheme.Hom.ker_comp, comap_map_of_flat_of_mono]
  refine hj.trans ?_
  rw [comap_sup_rayIdealSheaf_eq_ker k Ω hreg hN hne σ hα hβ, map_ker]

end Intersection

/-- The boundary ideal of a ray in a regular fan defines an effective Cartier divisor. -/
theorem isEffectiveCartier_rayIdealSheaf (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).IsEffectiveCartier := by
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
    rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h,
      map_rayChartIdeal_eq_span_chartVariable _ _ _ hb R]
  · exact ⟨1, IsSMulRegular.one _, by
      rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h, Ideal.span_singleton_one]
      simpa only [one_eq_top, Ideal.one_eq_top, equivOfIsAffine_symm_apply] using
        (map_one (equivOfIsAffine (X := affineChart R Φ.lattice σ.val)).symm).symm⟩

/-- The toric boundary of a regular fan is effective Cartier. -/
theorem isEffectiveCartier_boundaryIdealSheaf (hΦ : Φ.IsRegular) :
    (Φ.boundaryIdealSheaf R).IsEffectiveCartier := by
  classical
  let := Fintype.ofFinite Φ.Ray
  rw [hΦ.boundaryIdealSheaf_eq_prod R]
  exact TauCeti.isEffectiveCartier_prod fun ρ _ ↦ Φ.isEffectiveCartier_rayIdealSheaf R hΦ ρ

end TauCeti.Toric.Fan
