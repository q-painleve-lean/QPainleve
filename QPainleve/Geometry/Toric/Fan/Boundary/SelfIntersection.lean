/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Projective
public import QPainleve.Geometry.Toric.Fan.Adjacency
public import QPainleve.Geometry.Toric.Fan.Boundary.Intersection
public import QPainleve.Geometry.Toric.Fan.Picard.Presentation

import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.Geometry.Toric.Fan.Boundary.Equiv
import QPainleve.Geometry.Toric.Fan.Smooth

/-!
# Boundary intersections and the self-intersection recurrence of a toric surface

The Picard intersection pairing on prime ray classes computes the degree of a ray
divisor from its coefficients at a ray and its two neighbours.

The primitive generators immediately before and after a ray satisfy an integral
linear relation with that ray. The coefficient of the middle ray is the self-intersection
of its boundary divisor. This is the wall relation of Fulton, *Introduction to Toric
Varieties*, §5.1, and determines the next generator from the preceding pair and the
self-intersection. In positive cyclic coordinates, it gives each self-intersection
as the negative determinant of the neighboring primitive generators.
-/

public section

open AlgebraicGeometry Multiplicative
open TauCeti.AlgebraicGeometry (LineBundleClass)
open TauCeti.AlgebraicGeometry.Chow
open scoped Matrix

namespace QPainleve

/-- Toric self-intersection in positive cyclic order, from the two neighboring
primitive ray coordinates. -/
def toricBoundarySelfIntersection {m : ℕ} (ray : ZMod m → Fin 2 → ℤ) (j : ZMod m) : ℤ :=
  let u := ray (j - 1)
  let v := ray (j + 1)
  Int.neg (u 0 * v 1 - u 1 * v 0)

/-- The self-intersection is the negative determinant of the two neighboring rays. -/
@[simp]
theorem toricBoundarySelfIntersection_apply {m : ℕ} (ray : ZMod m → Fin 2 → ℤ) (j : ZMod m) :
    toricBoundarySelfIntersection ray j =
      (-(Matrix.det !![ray (j - 1) 0, ray (j - 1) 1; ray (j + 1) 0, ray (j + 1) 1])) := by
  rw [Matrix.det_fin_two_of]
  rfl

end QPainleve

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- The self-intersection of the prime boundary divisor associated to a ray. -/
noncomputable def rayBoundarySelfIntersection (hΦ : Φ.IsRegular)
    (hdim : Module.finrank ℤ N = 2) [(Φ.finiteFanScheme k).IsProjectiveOver k] (ρ : Φ.Ray) : ℤ :=
  letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
  letI := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := k) hΦ
  letI : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k) ↘ Spec (.of k)) :=
    (Φ.finiteFanScheme_over k).symm ▸ hdim ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec k hΦ
  let D := LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := k) hΦ ρ)
  intersectionBilinForm k (Φ.finiteFanScheme k) (Additive.ofMul D) (Additive.ofMul D)

/-- The boundary self-intersection is computed in the native Picard intersection pairing. -/
theorem rayBoundarySelfIntersection_def (hΦ : Φ.IsRegular) (hdim : Module.finrank ℤ N = 2)
    [(Φ.finiteFanScheme k).IsProjectiveOver k] (ρ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := k) hΦ
    let D := LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := k) hΦ ρ)
    Φ.rayBoundarySelfIntersection k hΦ hdim ρ =
      classIntersectionNumber k (Φ.finiteFanScheme k) D D := by
  simp only [rayBoundarySelfIntersection, intersectionBilinForm_apply, toMul_ofMul]

/-- A complete regular rank-two fan supplies the projective surface pairing for its rays. -/
noncomputable abbrev rayBoundarySelfIntersectionOfComplete (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Module.Basis (Fin 2) ℤ N) (ρ : Φ.Ray) : ℤ :=
  letI := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  Φ.rayBoundarySelfIntersection k hΦ ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)) ρ

/-- The complete-fan formula computes the square of the corresponding prime divisor class. -/
theorem rayBoundarySelfIntersectionOfComplete_def (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Module.Basis (Fin 2) ℤ N) (ρ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := k) hΦ
    let D := LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := k) hΦ ρ)
    Φ.rayBoundarySelfIntersectionOfComplete k hΦ hc b ρ =
      classIntersectionNumber k (Φ.finiteFanScheme k) D D := by
  simp only [rayBoundarySelfIntersectionOfComplete, rayBoundarySelfIntersection_def]

section Pairing

variable (Φ) [Nonempty Φ.cones] [decEq : DecidableEq Φ.Ray]
  (hΦ : Φ.IsRegular)

local notation "B" => intersectionBilinForm k (Φ.finiteFanScheme k)
local notation "R" => Φ.rayChartDivisorToPicard k hΦ

open Classical in
/-- The Picard pairing of two prime ray classes is the boundary self-intersection on the
diagonal, and the indicator of a common cone off the diagonal. -/
theorem intersectionBilinForm_rayChartDivisorToPicard_single_single
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    (hN : Module.finrank ℤ N = 2) (ρ τ : Φ.Ray) :
    let _ : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k) ↘ Spec (.of k)) :=
      (Φ.finiteFanScheme_over k).symm ▸ hN ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec k hΦ
    B (R (Pi.single ρ 1)) (R (Pi.single τ 1)) =
      if ρ = τ then Φ.rayBoundarySelfIntersection k hΦ hN ρ else
        if ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ then 1 else 0 := by
  intro _
  simp only [intersectionBilinForm_apply, rayChartDivisorToPicard_single, one_smul, toMul_ofMul]
  by_cases h : ρ = τ
  · subst τ
    simp only [rayBoundarySelfIntersection_def k, ite_true]
  · rw [ite_eq_right h]
    exact Φ.classIntersectionNumber_rayBoundaryPoint k hΦ hN h

open Classical in
/-- The degree of a ray divisor along a prime boundary component is the sum of its
coefficients at the two oriented neighbours plus its coefficient at the component
times the boundary self-intersection. -/
theorem intersectionBilinForm_rayChartDivisorToPicard_single
    (b : Module.Basis (Fin 2) ℤ N) (hc : Φ.IsComplete) (a : Φ.Ray → ℤ) {prev ρ next : Φ.Ray}
    (hprev : b.detDualEquiv prev.primitiveGenerator ρ.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, prev.toCone ≤ σ ∧ ρ.toCone ≤ σ)
    (hnext : b.detDualEquiv ρ.primitiveGenerator next.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ next.toCone ≤ σ) :
    let _ := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
    let _ : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k) ↘ Spec (.of k)) :=
      (Φ.finiteFanScheme_over k).symm ▸
      ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)) ▸
      Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec k hΦ
    B (R (Pi.single ρ 1)) (R a) =
      a prev + Φ.rayBoundarySelfIntersectionOfComplete k hΦ hc b ρ * a ρ + a next := by
  intro _ _
  let := Fintype.ofFinite Φ.Ray
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have hne : prev ≠ next := by
    intro h
    have hd := hprev.1
    rw [h, b.detDualEquiv_swap, hnext.1] at hd
    omega
  have hneigh := ray_neighbors_iff_of_det b hΦ hc hprev hnext
  let adjacent (τ : Φ.Ray) := ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ
  have hfilter : (Finset.univ.erase ρ).filter adjacent = {prev, next} := by
    ext τ
    simpa only [adjacent, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, ne_comm (a := τ) (b := ρ)] using hneigh τ
  have hsum : R a = ∑ τ, a τ • R (Pi.single τ 1) := by
    conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
    simp only [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hsum, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
  have hoff : ∑ τ ∈ Finset.univ.erase ρ, B (R (Pi.single ρ 1)) (a τ • R (Pi.single τ 1)) =
      a prev + a next := by
    rw [← Finset.sum_pair hne, ← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [map_zsmul, Φ.intersectionBilinForm_rayChartDivisorToPicard_single_single k hΦ hN,
      ite_eq_right (Finset.ne_of_mem_erase hτ).symm]
    by_cases h : adjacent τ <;> simp [adjacent] at h ⊢
  rw [hoff, map_zsmul, Φ.intersectionBilinForm_rayChartDivisorToPicard_single_single k hΦ hN,
    ite_eq_left rfl, Int.zsmul_eq_mul, mul_comm (a ρ)]
  abel

end Pairing

/-- The two distinct neighbours in the link of a ray determine its wall relation. -/
theorem primitiveGenerator_wallRelation_of_neighbors [(Φ.finiteFanScheme k).IsProjectiveOver k]
    (hΦ : Φ.IsRegular) (hN : Module.finrank ℤ N = 2) {prev ρ next : Φ.Ray}
    (hne : prev ≠ next)
    (hneighbors : ∀ τ : Φ.Ray, (ρ ≠ τ ∧ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) ↔
      τ = prev ∨ τ = next) :
    prev.primitiveGenerator + Φ.rayBoundarySelfIntersection k hΦ hN ρ • ρ.primitiveGenerator +
      next.primitiveGenerator = 0 := by
  classical
  let := Fintype.ofFinite Φ.Ray
  have hsum := Φ.rayBoundaryPoint_selfIntersection_smul_add_sum_eq_zero k hΦ hN ρ
  have hfilter : Finset.univ.filter (fun τ : Φ.Ray ↦
      ρ ≠ τ ∧ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) = {prev, next} := by
    ext τ
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using hneighbors τ
  rw [hfilter, Finset.sum_pair hne] at hsum
  simpa only [rayBoundarySelfIntersection_def k, add_left_comm, add_assoc] using hsum

/-- In a projective regular complete toric surface, the two oriented neighbours of a ray
satisfy the boundary self-intersection recurrence with its primitive generator. -/
theorem exists_rayBoundaryPoint_selfIntersection_relation
    (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (ρ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := k) hΦ
    let D := LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := k) hΦ ρ)
    ∃ prev next : Φ.Ray,
      b.detDualEquiv ρ.primitiveGenerator prev.primitiveGenerator = -1 ∧
      b.detDualEquiv ρ.primitiveGenerator next.primitiveGenerator = 1 ∧
      (∀ τ : Φ.Ray, (ρ ≠ τ ∧ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ) ↔
        τ = prev ∨ τ = next) ∧
      prev.primitiveGenerator +
        classIntersectionNumber k (Φ.finiteFanScheme k) D D • ρ.primitiveGenerator +
        next.primitiveGenerator = 0 := by
  intro D
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  obtain ⟨prev, next, hprev, hnext, hneighbors⟩ := exists_ray_neighbors b hΦ hc ρ
  have hne : prev ≠ next := by
    intro h
    rw [h] at hprev
    omega
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  refine ⟨prev, next, hprev, hnext, hneighbors, ?_⟩
  simpa only [rayBoundarySelfIntersection_def k] using
    primitiveGenerator_wallRelation_of_neighbors k hΦ hN hne hneighbors

/-- For a specified oriented pair of neighbours, the boundary self-intersection
determines the next primitive generator from the preceding two. -/
theorem primitiveGenerator_add_selfIntersection_smul_add_eq_zero
    (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    {prev ρ next : Φ.Ray}
    (hprev : b.detDualEquiv prev.primitiveGenerator ρ.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, prev.toCone ≤ σ ∧ ρ.toCone ≤ σ)
    (hnext : b.detDualEquiv ρ.primitiveGenerator next.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ next.toCone ≤ σ) :
    prev.primitiveGenerator +
      Φ.rayBoundarySelfIntersectionOfComplete k hΦ hc b ρ • ρ.primitiveGenerator +
      next.primitiveGenerator = 0 := by
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have hprevDet : b.detDualEquiv ρ.primitiveGenerator prev.primitiveGenerator = -1 := by
    rw [b.detDualEquiv_swap, hprev.1]
  have hne : prev ≠ next := by
    intro h
    rw [h, hnext.1] at hprevDet
    omega
  exact primitiveGenerator_wallRelation_of_neighbors k hΦ hN hne
    (ray_neighbors_iff_of_det b hΦ hc hprev hnext)

/-- The self-intersection of a toric boundary ray in positive cyclic order is the
negative determinant of its predecessor and successor. -/
theorem rayBoundarySelfIntersection_eq_neg_det_of_neighbors
    (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    {prev ρ next : Φ.Ray}
    (hprev : b.detDualEquiv prev.primitiveGenerator ρ.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, prev.toCone ≤ σ ∧ ρ.toCone ≤ σ)
    (hnext : b.detDualEquiv ρ.primitiveGenerator next.primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ next.toCone ≤ σ) :
    Φ.rayBoundarySelfIntersectionOfComplete k hΦ hc b ρ =
      -b.detDualEquiv prev.primitiveGenerator next.primitiveGenerator := by
  have h := congrArg (b.detDualEquiv prev.primitiveGenerator)
    (primitiveGenerator_add_selfIntersection_smul_add_eq_zero k b hΦ hc hprev hnext)
  simpa only [map_add, map_smul, map_zero, b.detDualEquiv_self, hprev.1,
    zero_add, smul_eq_mul, mul_one, eq_neg_iff_add_eq_zero] using h

open _root_.Module QPainleve in
/-- In positive cyclic coordinates, each ray's self-intersection equals the integer
self-intersection computed from its neighboring rays. -/
theorem rayBoundarySelfIntersection_eq_of_positiveRayCoordinates
    {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N)
    {m : ℕ} (e : ZMod m ≃ Φ.Ray)
    (he : ∀ j, b.detDualEquiv (e j).primitiveGenerator (e (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (e j).toCone ≤ σ ∧ (e (j + 1)).toCone ≤ σ) :
    (fun j ↦ Φ.rayBoundarySelfIntersectionOfComplete k hΦ hc b (e j)) =
      toricBoundarySelfIntersection (fun j ↦ b.repr (e j).primitiveGenerator) := by
  funext j
  have hp := he (j - 1)
  rw [sub_add_cancel] at hp
  rw [toricBoundarySelfIntersection_apply, Matrix.det_fin_two_of,
    rayBoundarySelfIntersection_eq_neg_det_of_neighbors k b hΦ hc hp (he j),
    Basis.detDualEquiv_apply, Basis.det_apply]
  simp only [Matrix.det_fin_two, Basis.toMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

open _root_.CategoryTheory
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- The two fan models are isomorphic over the coefficient field and their ray points
correspond, independently of the universe of the real vector space containing the fan. -/
theorem exists_rankTwo_fanSchemeComplexIso (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) :
    ∃ e : Φ.finiteFanScheme ℂ ≅ Φ.algebraicRealization, e.hom.IsOver (Spec (.of ℂ)) ∧
      ∀ ρ : Φ.Ray,
        e.hom (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val = (Φ.rayBoundaryPoint hΦ ρ).val := by
  let g := Φ.mapEquivIso (isIntegralLattice_intCast 2) b.equivFun.toAddEquiv
  let a := g.finiteFanSchemeIso ℂ
  let Ψ := Φ.mapEquiv (isIntegralLattice_intCast 2) b.equivFun.toAddEquiv
  let c := Ψ.finiteFanSchemeComplexIso
  let d := asIso g.toFanHom.algebraicMap
  have ha : a.hom.IsOver (Spec (.of ℂ)) := by
    change (g.finiteFanSchemeIso ℂ).hom.IsOver (Spec (.of ℂ))
    rw [FanEquiv.finiteFanSchemeIso_hom]
    infer_instance
  have hc : c.hom.IsOver (Spec (.of ℂ)) :=
    ⟨Fan.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap _⟩
  have hd : d.hom.IsOver (Spec (.of ℂ)) :=
    inferInstanceAs (g.toFanHom.algebraicMap.IsOver (Spec (.of ℂ)))
  refine ⟨a ≪≫ c ≪≫ d.symm, ?_, ?_⟩
  · exact inferInstanceAs ((a.hom ≫ c.hom ≫ d.inv).IsOver (Spec (.of ℂ)))
  intro ρ
  have hΨ : Ψ.IsRegular := g.isRegular_iff.mpr hΦ
  let τ := g.rayEquiv ρ
  let p := CodimensionOnePoint.mapOfIsOpenImmersion d.hom (Φ.rayBoundaryPoint hΦ ρ)
  have hp : p ∈ Set.range (Ψ.rayBoundaryPoint hΨ) := by
    have hnot : g.toFanHom.algebraicMap (Φ.rayBoundaryPoint hΦ ρ).val ∉
        Set.range (Ψ.denseTorusι ⟨τ.toCone⟩) := by
      change (Φ.rayBoundaryPoint hΦ ρ).val ∉
        g.toFanHom.algebraicMap ⁻¹' Set.range (Ψ.denseTorusι ⟨τ.toCone⟩)
      rw [g.preimage_range_denseTorusι ⟨ρ.toCone⟩ ⟨τ.toCone⟩]
      exact Φ.rayBoundaryPoint_notMem_range_denseTorusι hΦ ρ
    rw [Ψ.range_rayBoundaryPoint hΨ ⟨τ.toCone⟩]
    change p.val ∉ Set.range (Ψ.denseTorusι ⟨τ.toCone⟩)
    simpa only [p, CodimensionOnePoint.coe_mapOfIsOpenImmersion, d, asIso_hom] using hnot
  obtain ⟨r, hr⟩ := hp
  have hr' : d.hom (Φ.rayBoundaryPoint hΦ ρ).val = (Ψ.rayBoundaryPoint hΨ r).val :=
    by simpa only [p, CodimensionOnePoint.coe_mapOfIsOpenImmersion] using
      (congrArg Subtype.val hr).symm
  have hchart := g.mapsTo_affineToricChartι ρ.toCone
    ((Φ.rayBoundaryPoint_mem_range_affineToricChartι_iff hΦ ρ ρ.toCone).mpr le_rfl)
  change d.hom (Φ.rayBoundaryPoint hΦ ρ).val ∈
    Set.range (Ψ.affineToricChartι (g.coneEquiv ρ.toCone)) at hchart
  rw [← FanEquiv.toCone_rayEquiv, hr'] at hchart
  have hle := (Ψ.rayBoundaryPoint_mem_range_affineToricChartι_iff hΨ r τ.toCone).mp hchart
  have hEq : r = τ := Ray.primitiveGenerator_injective
    (r.primitiveGenerator_eq_of_toCone_le_hull τ.toCone_eq_hull_primitiveGenerator
      τ.primitiveGenerator_isPrimitive hle)
  change d.inv (c.hom (a.hom (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val)) =
    (Φ.rayBoundaryPoint hΦ ρ).val
  have ha' : a.hom (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val =
      (Ψ.rayBoundaryChartPoint (R := ℂ) hΨ τ).val :=
    by simpa only [a, FanEquiv.finiteFanSchemeIso_hom] using
      g.finiteFanSchemeHom_rayBoundaryChartPoint ℂ hΦ hΨ ρ
  rw [ha', Ψ.finiteFanSchemeComplexIso_hom_rayBoundaryChartPoint hΨ τ, ← hEq, ← hr',
    ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl


/-- The comparison of fan schemes pulls back the class of a ray divisor. -/
private theorem pullback_primeDivisorClass_of_rayPoints (hΦ : Φ.IsRegular)
    (e : Φ.finiteFanScheme ℂ ≅ Φ.algebraicRealization)
    (hpt : ∀ ρ : Φ.Ray,
      e.hom (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val = (Φ.rayBoundaryPoint hΦ ρ).val)
    (ρ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
    letI := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := ℂ) hΦ
    LineBundleClass.pullback e.hom
      (LineBundleClass.primeDivisorClass (Φ.rayBoundaryPoint hΦ ρ)) =
        LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ) := by
  let : Nonempty Φ.cones := ⟨ρ.toCone⟩
  let := Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
  let := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := ℂ) hΦ
  let f := e.hom
  let hD := Φ.isEffectiveCartier_rayBoundaryIdeal hΦ ρ
  let hE := Φ.isEffectiveCartier_rayDivisorIdeal ℂ hΦ ρ
  have heq : (Φ.rayBoundaryIdeal hΦ ρ).comap f = Φ.rayDivisorIdeal ℂ hΦ ρ := by
    rw [Φ.rayBoundaryIdeal_def, Φ.rayDivisorIdeal_def ℂ, ← hpt ρ]
    exact Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply f _
  let hf : ((Φ.rayBoundaryIdeal hΦ ρ).comap f).IsEffectiveCartier := heq.symm ▸ hE
  rw [LineBundleClass.primeDivisorClass_def, LineBundleClass.primeDivisorClass_def,
    LineBundleClass.mk_toInvertibleSheaf_congr _ hD (Φ.rayBoundaryIdeal_def hΦ ρ).symm,
    LineBundleClass.mk_toInvertibleSheaf_congr _ hE (Φ.rayDivisorIdeal_def ℂ hΦ ρ).symm,
    LineBundleClass.pullback_inv]
  congr 1
  exact (hD.pullback_mk_toInvertibleSheaf hf).trans
    (LineBundleClass.mk_toInvertibleSheaf_congr hf hE heq)

private theorem classIntersectionNumber_pullback_fanSurfaceIso [Nonempty Φ.cones]
    [Φ.algebraicRealization.IsProjectiveOver ℂ] (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) (e : Φ.finiteFanScheme ℂ ≅ Φ.algebraicRealization)
    [e.hom.IsOver (Spec (.of ℂ))] (L M : LineBundleClass Φ.algebraicRealization) :
    classIntersectionNumber ℂ (Φ.finiteFanScheme ℂ)
      (LineBundleClass.pullback e.hom L) (LineBundleClass.pullback e.hom M) =
      classIntersectionNumber ℂ Φ.algebraicRealization L M := by
  have hd := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let : (Φ.finiteFanScheme ℂ).IsProjectiveOver ℂ :=
    Scheme.IsProjectiveOver.of_isClosedImmersion ℂ e.hom
  let : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme ℂ) ↘ Spec (.of ℂ)) :=
    hd ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec ℂ hΦ
  let : SmoothOfRelativeDimension 2 (Φ.algebraicRealization ↘ Spec (.of ℂ)) :=
    hd ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  simpa only [picardPullbackIsometry_apply, intersectionBilinForm_apply, toMul_ofMul] using
    (picardPullbackIsometry ℂ e).map_app (Additive.ofMul M) (Additive.ofMul L)

/-- The intersection of corresponding ray divisors agrees in the two fan realizations. -/
theorem classIntersectionNumber_rayBoundaryPoint_finiteFanSchemeComplexIso
    [Φ.algebraicRealization.IsProjectiveOver ℂ]
    (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N) (ρ τ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
    letI := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := ℂ) hΦ
    classIntersectionNumber ℂ (Φ.finiteFanScheme ℂ)
      (LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ))
      (LineBundleClass.primeDivisorClass (Φ.rayBoundaryChartPoint (R := ℂ) hΦ τ)) =
    classIntersectionNumber ℂ Φ.algebraicRealization
      (LineBundleClass.primeDivisorClass (Φ.rayBoundaryPoint hΦ ρ))
      (LineBundleClass.primeDivisorClass (Φ.rayBoundaryPoint hΦ τ)) := by
  let : Nonempty Φ.cones := ⟨ρ.toCone⟩
  obtain ⟨e, he, hpt⟩ := Φ.exists_rankTwo_fanSchemeComplexIso hΦ b
  rw [← Φ.pullback_primeDivisorClass_of_rayPoints hΦ e hpt ρ,
    ← Φ.pullback_primeDivisorClass_of_rayPoints hΦ e hpt τ]
  exact Φ.classIntersectionNumber_pullback_fanSurfaceIso hΦ b e _ _

/-- The ray-coefficient presentations of the two Picard groups agree under pullback. -/
private theorem pullback_rayDivisorToPicard_of_rayPoints [Nonempty Φ.cones]
    (hΦ : Φ.IsRegular) (e : Φ.finiteFanScheme ℂ ≅ Φ.algebraicRealization)
    (hpt : ∀ ρ : Φ.Ray,
      e.hom (Φ.rayBoundaryChartPoint (R := ℂ) hΦ ρ).val = (Φ.rayBoundaryPoint hΦ ρ).val)
    (a : Φ.Ray → ℤ) :
    LineBundleClass.pullback e.hom
      (Φ.rayDivisorToPicard hΦ a).toMul = (Φ.rayChartDivisorToPicard ℂ hΦ a).toMul := by
  classical
  let := Fintype.ofFinite Φ.Ray
  let := Φ.uniqueFactorizationMonoid_stalk_algebraicRealization hΦ
  let := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := ℂ) hΦ
  let L := (LineBundleClass.pullbackHom e.hom).toAdditive
  suffices h : L (Φ.rayDivisorToPicard hΦ a) = Φ.rayChartDivisorToPicard ℂ hΦ a by
    simpa only [L, MonoidHom.toAdditive_apply_apply, LineBundleClass.pullbackHom_apply,
      toMul_ofMul] using congrArg Additive.toMul h
  rw [← Finset.univ_sum_single a, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Φ.rayDivisorToPicard_single, Φ.rayChartDivisorToPicard_single ℂ, map_zsmul]
  congr 1
  simp only [L, MonoidHom.toAdditive_apply_apply, LineBundleClass.pullbackHom_apply,
    toMul_ofMul, Φ.pullback_primeDivisorClass_of_rayPoints hΦ e hpt ρ]

/-- Intersection of ray-coefficient classes agrees under the comparison of fan schemes. -/
theorem classIntersectionNumber_rayDivisors_finiteFanSchemeComplexIso [Nonempty Φ.cones]
    [Φ.algebraicRealization.IsProjectiveOver ℂ]
    (hΦ : Φ.IsRegular) (d : Module.Basis (Fin 2) ℤ N) (a b : Φ.Ray → ℤ) :
    classIntersectionNumber ℂ (Φ.finiteFanScheme ℂ)
      (Φ.rayChartDivisorToPicard ℂ hΦ a).toMul
      (Φ.rayChartDivisorToPicard ℂ hΦ b).toMul =
    classIntersectionNumber ℂ Φ.algebraicRealization
      (Φ.rayDivisorToPicard hΦ a).toMul (Φ.rayDivisorToPicard hΦ b).toMul := by
  obtain ⟨e, he, hpt⟩ := Φ.exists_rankTwo_fanSchemeComplexIso hΦ d
  rw [← Φ.pullback_rayDivisorToPicard_of_rayPoints hΦ e hpt a,
    ← Φ.pullback_rayDivisorToPicard_of_rayPoints hΦ e hpt b]
  exact Φ.classIntersectionNumber_pullback_fanSurfaceIso hΦ d e _ _

end TauCeti.Toric.Fan
