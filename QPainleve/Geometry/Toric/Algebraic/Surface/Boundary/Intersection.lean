/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.StrictTransform
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.FiniteFanScheme
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection

import Mathlib.Data.Set.Card
import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Node.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Intersections of toric boundary divisors

On a rank-two regular toric fan, distinct ray divisors are disjoint unless their rays
share a cone. If they do, the intersection is the single reduced distinguished point
of that cone, as a closed subscheme over the coefficient field. In the projective case
this gives the off-diagonal entries of the Picard intersection pairing. The principal character
relations then give the lattice relation involving each ray's self-intersection.

See Fulton, *Introduction to Toric Varieties*, §§3.1 and 5.1.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (LineBundleClass)
open TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

variable (Φ : Fan i) (hΦ : Φ.IsRegular) (hN : Module.finrank ℤ N = 2) {ρ τ : Φ.Ray}

private theorem isIso_comp_structureMap_of_ker_eq_distinguishedPoint
    {Z : Scheme.{u}} (g : Z ⟶ (Φ.finiteFanScheme k)) [IsClosedImmersion g] (σ : Φ.cones)
    (h : g.ker = (Φ.distinguishedSection (R := k) σ).ker) :
    IsIso (g ≫ (Φ.finiteFanSchemeToSpec k)) := by
  let p := Φ.distinguishedSection (R := k) σ
  have hp := Φ.distinguishedSection_comp_finiteFanSchemeToSpec (R := k) σ
  let e := IsClosedImmersion.lift p g h.ge
  have he : e ≫ p = g := IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq g p e he h
  rw [← he, Category.assoc, hp, Category.comp_id]
  infer_instance

variable [Infinite k]

omit [Infinite k] in
include hN in
open Classical in
/-- On a projective regular toric surface, distinct ray classes have intersection number one
when their rays lie in a common cone, and zero otherwise. -/
theorem classIntersectionNumber_rayBoundaryPoint [(Φ.finiteFanScheme k).IsProjectiveOver k]
    (hne : ρ ≠ τ) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := hΦ.uniqueFactorizationMonoid_stalk k
    classIntersectionNumber k (Φ.finiteFanScheme k)
        (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint k ρ))
        (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint k τ)) =
      if ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ then 1 else 0 := by
  classical
  let X := (Φ.finiteFanScheme k)
  let I : X.IdealSheafData :=
    vanishingIdeal ⟨closure {(Φ.rayGenericPoint k ρ).val}, isClosed_closure⟩
  let J : X.IdealSheafData :=
    vanishingIdeal ⟨closure {(Φ.rayGenericPoint k τ).val}, isClosed_closure⟩
  have : Nonempty Φ.cones := ⟨ρ.toCone⟩
  have := hΦ.uniqueFactorizationMonoid_stalk k
  have hdim : topologicalKrullDim X ≤ 2 := by
    have : SmoothOfRelativeDimension 2 (Φ.finiteFanSchemeToSpec k) :=
      hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
    exact (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (Φ.finiteFanSchemeToSpec k)).mp inferInstance
  have hpq := (Fan.rayGenericPoint_injective k).ne hne
  split_ifs with h
  · obtain ⟨σ, hρ, hτ⟩ := h
    let K := I.comap J.subschemeι
    let g := K.subschemeι ≫ J.subschemeι
    have hg : g.ker = I ⊔ J := by simp [g, K, Scheme.Hom.ker_comp]
    have hg' := hg.trans (by
      simpa only [rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint _ k] using
        Φ.sup_rayIdealSheaf_eq_ker_distinguishedSection k hΦ hN hne σ hρ hτ)
    have : IsIso (K.subscheme ↘ Spec (.of k)) := by
      rw [over_eq_subschemeι_comp, over_eq_subschemeι_comp, Fan.finiteFanScheme_over k,
        ← Category.assoc]
      exact isIso_comp_structureMap_of_ker_eq_distinguishedPoint k Φ g σ hg'
    have hrank := Scheme.Hom.finrank_eq_one_of_isIso (K.subscheme ↘ Spec (.of k))
    rw [LineBundleClass.primeDivisorClass_def,
      LineBundleClass.primeDivisorClass_def,
      classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι k _ _
        ((isEffectiveCartier_vanishingIdeal_closure_singleton
          (Φ.rayGenericPoint k τ).property).topologicalKrullDim_subscheme_le
          (d := 1) hdim)
        (IsEffectiveCartier.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne
          (isEffectiveCartier_vanishingIdeal_closure_singleton
            (Φ.rayGenericPoint k ρ).property)
          hpq.symm) default]
    have hr : (K.subscheme ↘ Spec (.of k)).finrank default = 1 := congrFun hrank _
    rw [hr, Nat.cast_one]
  · have htop : I ⊔ J = ⊤ := by
      simpa only [rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint _ k]
        using Φ.sup_rayIdealSheaf_eq_top k h
    let hI := isEffectiveCartier_vanishingIdeal_closure_singleton
      (Φ.rayGenericPoint k ρ).property
    let hJ := isEffectiveCartier_vanishingIdeal_closure_singleton
      (Φ.rayGenericPoint k τ).property
    let hIJ := IsEffectiveCartier.comap_subschemeι_vanishingIdeal_closure_singleton_of_ne
      hI hpq.symm
    have hzero : ¬ ((I.support : Set X) ∩ (J.support : Set X)).Nonempty := by
      rw [← Closeds.coe_inf, ← support_sup, htop, support_top]
      exact Set.not_nonempty_empty
    have hJdim := hJ.topologicalKrullDim_subscheme_le (d := 1) hdim
    rw [LineBundleClass.primeDivisorClass_def, LineBundleClass.primeDivisorClass_def]
    apply le_antisymm (le_of_not_gt
      ((classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_iff_support_inter_nonempty
        k hI hJ hJdim hIJ).not.mpr hzero))
    rw [classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι
      k hI hJ hJdim hIJ default]
    exact Int.natCast_nonneg _

include hN in
open Classical in
omit [Infinite k] in
/-- The self-intersection of a ray divisor gives the integral relation between its
primitive generator and those of the distinct rays sharing a cone with it. -/
theorem rayBoundaryPoint_selfIntersection_smul_add_sum_eq_zero
    [(Φ.finiteFanScheme k).IsProjectiveOver k] [Fintype Φ.Ray] (ρ : Φ.Ray) :
    letI : Nonempty Φ.cones := ⟨ρ.toCone⟩
    letI := hΦ.uniqueFactorizationMonoid_stalk k
    let D := LineBundleClass.primeDivisorClass (Φ.rayGenericPoint k ρ)
    classIntersectionNumber k (Φ.finiteFanScheme k) D D • ρ.primitiveGenerator +
      ∑ τ ∈ Finset.univ.filter (fun τ : Φ.Ray ↦
        ρ ≠ τ ∧ ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ), τ.primitiveGenerator = 0 := by
  classical
  let X := (Φ.finiteFanScheme k)
  intro D
  have : Nonempty Φ.cones := ⟨ρ.toCone⟩
  have := hΦ.uniqueFactorizationMonoid_stalk k
  have : Nonempty X := ⟨(Φ.rayGenericPoint k ρ).val⟩
  have : SmoothOfRelativeDimension 2 (Φ.finiteFanSchemeToSpec k) :=
    hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have hdim : topologicalKrullDim X = 2 :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Φ.finiteFanSchemeToSpec k)
  have := Φ.lattice.free
  let b := Module.Free.chooseBasis ℤ N
  apply b.ext_elem_iff.mpr
  intro j
  let m := (b.coord j).toAddMonoidHom
  let f := classIntersectionForm k hdim.le (Additive.ofMul D)
  have hPic : Φ.rayChartDivisorToPicard (R := k) hΦ (Φ.characterDivisor m) = 0 :=
    (Φ.exact_characterDivisor_rayChartDivisorToPicard (R := k) hΦ _).mpr ⟨m, rfl⟩
  rw [Φ.rayChartDivisorToPicard_apply (R := k)] at hPic
  have hz := congrArg f hPic
  simp only [map_sum, map_zsmul, map_zero, Int.zsmul_eq_mul, f,
    classIntersectionForm_apply, toMul_ofMul, characterDivisor_apply] at hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)] at hz
  -- Evaluate the representation coordinate using the basis's bundled linear map.
  change b.coord j (_ + _) = b.coord j 0
  simp only [map_add, map_zsmul, map_sum, map_zero, Int.zsmul_eq_mul]
  rw [← hz]
  congr 1
  · exact mul_comm _ _
  · rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ ρ)]
    simp only [ne_self_iff_false, false_and, ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro τ hτ
    have hne : ρ ≠ τ := Ne.symm (Finset.mem_erase.mp hτ).1
    rw [Φ.classIntersectionNumber_rayBoundaryPoint k hΦ hN hne]
    by_cases h : ∃ σ : Φ.cones, ρ.toCone ≤ σ ∧ τ.toCone ≤ σ <;> simp [h, hne, m]

end TauCeti.Toric.Fan
