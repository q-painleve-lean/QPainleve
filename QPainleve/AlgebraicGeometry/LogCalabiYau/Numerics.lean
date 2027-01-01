/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Complexity
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Chow.Ample
import QPainleve.AlgebraicGeometry.Chow.Boundary.Cycle
import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import QPainleve.LinearAlgebra.BilinearForm.Characteristic
import QPainleve.LinearAlgebra.BilinearForm.Primitive
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.SmoothRationalCurve
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

/-!
# Numerical theory of cycle pairs and marked boundaries

Establishes the intersection-theoretic invariants of log Calabi–Yau cycle pairs and marked surface
pairs:

* For a `CyclePair`: adjunction for boundary components, `D² = K_Y²`, Noether's formula
  `rank Pic(Y) + D² = 10`, `D² ≤ 9`, freeness/finiteness and unimodularity of the Picard lattice,
  characteristicity of `[D]`, evenness of `D^⊥`, equivalence of `IsNefSquareZero` with
  `∀ j, D · D_j = 0`, nef square-zero Gram matrix (negative cycle Laplacian), and root-freeness
  when `D^⊥ = ⊥`.
* For a `MarkedPair`: numerical tests for nefness, square zero, and primitivity directly in the
  fixed marking lattice.

## Main declarations

* `QPainleve.SurfacePair.hasBoundaryComplexity_iff_of_pairIso`,
  `QPainleve.SurfacePair.finrank_picard_eq_of_pairIso`,
  `QPainleve.SurfacePair.classIntersectionNumber_boundary_self_eq_of_pairIso`, and
  `QPainleve.SurfacePair.exists_nef_square_zero_boundary_of_pairIso`: pair-isomorphism invariance
  of boundary complexity, Picard rank, boundary self-intersection, and nef square-zero boundaries.
* `QPainleve.NumberedSurfacePair.not_disjoint_boundary_of_boundaryOrthogonal_eq_bot`,
  `QPainleve.NumberedSurfacePair.intersectionBilinForm_boundary_eq_zero_of_mem_boundaryOrthogonal`,
  and `QPainleve.NumberedSurfacePair.primeDivisorClass_boundaryPrime_injective_of_nef_square_zero`:
  boundary-orthogonal and nef square-zero properties for general numbered surface pairs.
* `QPainleve.CyclePair.classIntersectionNumber_canonical_self`: `K_Y² = D²`.
* `QPainleve.CyclePair.isNefSquareZero_iff_forall_boundaryPrime_eq_zero` and
  `QPainleve.CyclePair.classIntersectionNumber_boundaryPrime`: nef square-zero characterization
  `∀ j, D · D_j = 0` and negative cycle Laplacian Gram matrix.
* `QPainleve.CyclePair.finrank_picard_add_boundary_self`,
  `QPainleve.CyclePair.one_le_finrank_picard`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_le_nine`,
  `QPainleve.CyclePair.hasBoundaryComplexity`,
  `QPainleve.CyclePair.hasBoundaryComplexity_of_isNefSquareZero`, and
  `QPainleve.CyclePair.finrank_picard_of_isNefSquareZero`: Noether's formula `rank Pic + D² = 10`,
  `D² ≤ 9`, and boundary complexity `e(U) = 12 - D² - n`.
* `QPainleve.CyclePair.free_picard`, `QPainleve.CyclePair.finite_picard`,
  `QPainleve.CyclePair.isPerfPair_intersectionBilinForm`,
  `QPainleve.CyclePair.isCharacteristic_boundaryLineBundleClass`, and
  `QPainleve.CyclePair.even_self_intersection_of_mem_boundaryOrthogonal`: lattice structure of
  `Pic(Y)` and evenness of `D^⊥`.
* `QPainleve.MarkedPair.isNef_iff_nonneg_boundaryClass`,
  `QPainleve.MarkedPair.nef_square_zero_iff`, `QPainleve.MarkedPair.primitive_nef_square_zero_iff`:
  lattice-level numerical criteria for marked boundaries.
-/

public section

open AlgebraicGeometry CategoryTheory
open Scheme Scheme.IdealSheafData TauCeti TauCeti.AlgebraicGeometry

namespace QPainleve

universe u v

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

namespace SurfacePair

variable {M N : SurfacePair k}

local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

/-- Boundary complexity is invariant under surface-pair isomorphisms. -/
theorem hasBoundaryComplexity_iff_of_pairIso (e : M.pair ≅ N.pair) (c : ℤ) :
    M.boundaryIdeal.HasBoundaryComplexity c ↔ N.boundaryIdeal.HasBoundaryComplexity c := by
  rw [← comap_boundaryIdeal_surfaceIso e,
    N.boundaryIdeal.hasBoundaryComplexity_comap_iso (surfaceIso e)]

/-- The Picard rank of a surface pair is invariant under pair isomorphisms. -/
theorem finrank_picard_eq_of_pairIso (e : M.pair ≅ N.pair) :
    Module.finrank ℤ (Additive (LineBundleClass M.surface)) =
      Module.finrank ℤ (Additive (LineBundleClass N.surface)) :=
  (Chow.picardPullbackIsometry k (surfaceIso e)).toLinearEquiv.finrank_eq.symm

/-- The boundary self-intersection `D²` of a prestable surface pair is invariant under pair
isomorphisms. -/
theorem classIntersectionNumber_boundary_self_eq_of_pairIso
    [PrestableFamily (M.boundary ↘ S)] [PrestableFamily (N.boundary ↘ S)] (e : M.pair ≅ N.pair) :
    Chow.classIntersectionNumber k M.surface
        M.boundaryLineBundleClass M.boundaryLineBundleClass =
      Chow.classIntersectionNumber k N.surface
        N.boundaryLineBundleClass N.boundaryLineBundleClass := by
  have h : LineBundleClass.pullback (surfaceIso e).hom N.boundaryLineBundleClass =
      M.boundaryLineBundleClass :=
    pullback_boundaryLineBundleClass e M.isEffectiveCartier_boundaryIdeal
      N.isEffectiveCartier_boundaryIdeal
  rw [← h, Chow.classIntersectionNumber_pullback_of_isIso]

/-- A surface pair isomorphism transports a Cartier boundary with nef class of
self-intersection zero to a boundary with the same properties. -/
theorem exists_nef_square_zero_boundary_of_pairIso
    (f : M.pair ≅ N.pair) (h : M.boundaryIdeal.IsEffectiveCartier)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) classOf(h))
    (hsq : Chow.classIntersectionNumber k M.surface classOf(h) classOf(h) = 0) :
    ∃ h' : N.boundaryIdeal.IsEffectiveCartier, LineBundleClass.IsNef k (N.surface ↘ S) classOf(h') ∧
      Chow.classIntersectionNumber k N.surface classOf(h') classOf(h') = 0 := by
  let e := surfaceIso f.symm
  have h' : N.boundaryIdeal.IsEffectiveCartier :=
    comap_boundaryIdeal_surfaceIso f.symm ▸ h.comap (surfaceIso f.symm).hom
  have hclass : LineBundleClass.pullback e.hom classOf(h) = classOf(h') :=
    pullback_boundaryLineBundleClass f.symm h' h
  refine ⟨h', ?_, ?_⟩
  · rw [← hclass]
    simpa only [comp_over] using hnef.pullback e.hom
  · rw [← hclass, Chow.classIntersectionNumber_pullback_of_isIso, hsq]

end SurfacePair

namespace NumberedSurfacePair

open SurfacePair

variable [IsSepClosed k] {n : ℕ} [NeZero n] (P : NumberedSurfacePair k n)

/-- The boundary of a numbered surface pair has finitely many prime components. -/
theorem finite_boundaryPrimes : P.boundaryIdeal.boundaryPrimes.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (ZMod n)
    (P.cycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal))

/-- The boundary of an `n`-component numbered surface pair has `n` prime components. -/
@[simp]
theorem ncard_boundaryPrimes : P.boundaryIdeal.boundaryPrimes.ncard = n := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (P.cycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal).symm,
    Nat.card_eq_fintype_card, ZMod.card]

/-- If the boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` is trivial, then no prime divisor on
`P.surface` is disjoint from the boundary. -/
theorem not_disjoint_boundary_of_boundaryOrthogonal_eq_bot
    (hbot : P.boundaryOrthogonal = ⊥) (q : CodimensionOnePoint P.surface) :
    ¬ Disjoint (closure {(q : P.surface)}) (P.boundaryIdeal.support : Set P.surface) := by
  intro hdisj
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (P.surface ↘ S) (n := 2)
  have hmem : Additive.ofMul (LineBundleClass.primeDivisorClass q) ∈ P.boundaryOrthogonal := by
    rw [P.mem_boundaryOrthogonal_iff]
    intro j
    have hbj : (P.boundaryPrime j : P.surface) ∈ P.boundaryIdeal.support :=
      (P.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self j)
    have hne : P.boundaryPrime j ≠ q := fun heq ↦
      Set.disjoint_left.mp hdisj (subset_closure (Set.mem_singleton _)) (heq ▸ hbj)
    have hsub : closure {(P.boundaryPrime j : P.surface)} ⊆ P.boundaryIdeal.support :=
      P.boundaryIdeal.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hbj)
    have hinter : ¬ (closure {(P.boundaryPrime j : P.surface)} ∩
        closure {(q : P.surface)}).Nonempty := by
      rintro ⟨x, hx₁, hx₂⟩
      exact Set.disjoint_left.mp hdisj hx₂ (hsub hx₁)
    rw [Chow.intersectionBilinForm_apply, toMul_ofMul, toMul_ofMul]
    have hnonneg := Chow.classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim.le hne
    have hnpos : ¬ 0 < Chow.classIntersectionNumber k P.surface
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j))
        (LineBundleClass.primeDivisorClass q) := by
      rwa [Chow.classIntersectionNumber_primeDivisorClass_pos_iff k hdim.le hne]
    omega
  rw [hbot, Submodule.mem_bot] at hmem
  have hqOne : LineBundleClass.primeDivisorClass q = 1 := Additive.ofMul.injective hmem
  obtain ⟨H₀, hH⟩ := Scheme.IsProjectiveOver.exists_isAmple k P.surface
  have hpos := Chow.classIntersectionNumber_primeDivisorClass_pos_of_isAmple k hdim q hH
  exact (ne_of_gt hpos) (by rw [hqOne, Chow.classIntersectionNumber_one_left])

/-- Every class in `D^⊥` pairs trivially with the total boundary class `[D]`. -/
theorem intersectionBilinForm_boundary_eq_zero_of_mem_boundaryOrthogonal
    {x : Additive (LineBundleClass P.surface)} (hx : x ∈ P.boundaryOrthogonal) :
    Chow.intersectionBilinForm k P.surface (Additive.ofMul P.boundaryLineBundleClass) x = 0 := by
  rw [P.ofMul_boundaryLineBundleClass_eq_sum, LinearMap.BilinForm.sum_left]
  exact Finset.sum_eq_zero fun j _ ↦ (P.mem_boundaryOrthogonal_iff x).mp hx j

/-- On a numbered surface pair with nef square-zero boundary, distinct components have distinct
Picard classes. -/
theorem primeDivisorClass_boundaryPrime_injective_of_nef_square_zero
    (hnef : P.boundaryLineBundleClass.IsNef k (P.surface ↘ S))
    (hsq : Chow.classIntersectionNumber k P.surface
      P.boundaryLineBundleClass P.boundaryLineBundleClass = 0) :
    Function.Injective (fun j ↦ LineBundleClass.primeDivisorClass (P.boundaryPrime j)) :=
  fun i j hij ↦ P.boundaryPrime_injective
    (P.isEffectiveCartier_boundaryIdeal.primeDivisorClass_injOn_of_isPreconnected_of_isNef
      P.isConnected_support_boundaryIdeal.isPreconnected hnef hsq
      ((P.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self i))
      ((P.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self j)) hij)

end NumberedSurfacePair

namespace CyclePair

open SurfacePair

variable [IsSepClosed k] {n : ℕ} [NeZero n] {P Q : CyclePair k n}

/-- On any cycle pair, `K_Y² = D²`. -/
theorem classIntersectionNumber_canonical_self (P : CyclePair k n) :
    Chow.classIntersectionNumber k P.surface
        (LineBundleClass.mk (Scheme.canonicalBundle k P.surface 2))
        (LineBundleClass.mk (Scheme.canonicalBundle k P.surface 2)) =
      Chow.classIntersectionNumber k P.surface
        P.boundaryLineBundleClass P.boundaryLineBundleClass := by
  have hdim : topologicalKrullDim P.surface ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (P.surface ↘ S) (n := 2)).le
  rw [← P.anticanonical, Chow.classIntersectionNumber_inv_inv k hdim]

/-- **Smooth rational curves on a cycle pair.** For any effective Cartier curve `C ≅ ℙ¹_k` on
`P.surface`, adjunction gives `C · D = C² + 2`. In particular, a `(-1)`-curve meets `D` with
multiplicity `1` and a `(-2)`-curve is orthogonal to `D`. -/
theorem classIntersectionNumber_boundary_eq_self_add_two (P : CyclePair k n)
    {C : P.surface.IdealSheafData} (hC : C.IsEffectiveCartier)
    (e : C.subscheme ≅ projectiveLine k) [e.hom.IsOver S] :
    Chow.classIntersectionNumber k P.surface (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        P.boundaryLineBundleClass =
      Chow.classIntersectionNumber k P.surface (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ + 2 :=
  hC.classIntersectionNumber_eq_self_add_two_of_anticanonical e (by
    rw [← LineBundleClass.mk_canonicalBundle_eq_mk_det k 2, inv_inv]
    exact P.anticanonical.symm)

/-- A smooth rational `(-1)`-curve on a cycle pair meets the boundary with multiplicity `1`. -/
theorem classIntersectionNumber_boundary_eq_one_of_neg_one (P : CyclePair k n)
    {C : P.surface.IdealSheafData} (hC : C.IsEffectiveCartier)
    (e : C.subscheme ≅ projectiveLine k) [e.hom.IsOver S]
    (hsq : Chow.classIntersectionNumber k P.surface (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ = -1) :
    Chow.classIntersectionNumber k P.surface (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        P.boundaryLineBundleClass = 1 := by
  rw [P.classIntersectionNumber_boundary_eq_self_add_two hC e, hsq]
  norm_num

/-- A smooth rational `(-2)`-curve on a cycle pair has intersection zero with the boundary. -/
theorem classIntersectionNumber_boundary_eq_zero_of_neg_two (P : CyclePair k n)
    {C : P.surface.IdealSheafData} (hC : C.IsEffectiveCartier)
    (e : C.subscheme ≅ projectiveLine k) [e.hom.IsOver S]
    (hsq : Chow.classIntersectionNumber k P.surface (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ = -2) :
    Chow.classIntersectionNumber k P.surface (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        P.boundaryLineBundleClass = 0 := by
  rw [P.classIntersectionNumber_boundary_eq_self_add_two hC e, hsq]
  norm_num

/-- A pair isomorphism transports the nef square-zero boundary condition. -/
theorem isNefSquareZero_of_pairIso (e : P.pair ≅ Q.pair) (h : P.IsNefSquareZero) :
    Q.IsNefSquareZero := by
  obtain ⟨h', hnef', hsq'⟩ := SurfacePair.exists_nef_square_zero_boundary_of_pairIso
    e P.isEffectiveCartier_boundaryIdeal (P.isNefSquareZero_def.mp h).1
    (P.isNefSquareZero_def.mp h).2
  exact Q.isNefSquareZero_def.mpr ⟨hnef', hsq'⟩

/-- The nef square-zero boundary condition is invariant under pair isomorphisms. -/
theorem isNefSquareZero_iff_of_pairIso (e : P.pair ≅ Q.pair) :
    P.IsNefSquareZero ↔ Q.IsNefSquareZero :=
  ⟨isNefSquareZero_of_pairIso e, isNefSquareZero_of_pairIso e.symm⟩

/-- A pair isomorphism transports the root-free condition (absence of internal `(-2)`-curves). -/
theorem isRootFree_of_pairIso (e : P.pair ≅ Q.pair) (h : P.IsRootFree) :
    Q.IsRootFree := by
  rw [isRootFree_def] at h ⊢
  intro r hr
  let f := surfaceIso e
  let r' := CodimensionOnePoint.mapOfIsOpenImmersion f.inv r
  have hmap : CodimensionOnePoint.mapOfIsOpenImmersion f.hom r' = r := by
    apply Subtype.ext
    simp only [r', CodimensionOnePoint.coe_mapOfIsOpenImmersion, ← Scheme.Hom.comp_apply,
      Iso.inv_hom_id, Scheme.Hom.id_base, TopCat.coe_id, id_eq]
  have hpull : LineBundleClass.pullback f.hom (LineBundleClass.primeDivisorClass r) =
      LineBundleClass.primeDivisorClass r' := by
    rw [← hmap]
    exact LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion f.hom r'
  have hdisj : Disjoint (closure {(r' : P.surface)}) P.boundaryIdeal.support := by
    rw [Set.disjoint_left]
    intro x hx hxB
    have hfx : f.hom x ∈ closure {(r : Q.surface)} := by
      have hsub : f.hom '' closure {(r' : P.surface)} ⊆ closure {(r : Q.surface)} := by
        refine (image_closure_subset_closure_image f.hom.continuous).trans ?_
        simpa only [Set.image_singleton, ← CodimensionOnePoint.coe_mapOfIsOpenImmersion f.hom r',
          hmap] using Set.Subset.rfl
      exact hsub ⟨x, hx, rfl⟩
    have hfxB : f.hom x ∈ Q.boundaryIdeal.support := by
      rw [← SurfacePair.comap_boundaryIdeal_surfaceIso e,
        Scheme.IdealSheafData.support_comap] at hxB
      exact hxB
    exact Set.disjoint_left.mp hr hfx hfxB
  have hne := h r' hdisj
  rwa [← hpull, Chow.classIntersectionNumber_pullback_of_isIso] at hne

/-- Absence of internal `(-2)`-curves is invariant under pair isomorphisms. -/
theorem isRootFree_iff_of_pairIso (e : P.pair ≅ Q.pair) :
    P.IsRootFree ↔ Q.IsRootFree :=
  ⟨isRootFree_of_pairIso e, isRootFree_of_pairIso e.symm⟩

/-- On a cycle pair with nef square-zero boundary, the Gram matrix of the numbered boundary primes
is the negative cycle Laplacian. -/
theorem classIntersectionNumber_boundaryPrime (P : CyclePair k n) (h : P.IsNefSquareZero)
    (i j : ZMod n) :
    Chow.classIntersectionNumber k P.surface
        (LineBundleClass.primeDivisorClass (P.boundaryPrime i))
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j)) =
      (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) := by
  have h' := P.cycle.intersectionBilinForm_numberedPrime P.isEffectiveCartier_boundaryIdeal
    (P.isNefSquareZero_def.mp h).1 (P.isNefSquareZero_def.mp h).2 i j
  simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul, ← P.boundaryPrime_def] using h'

/-- On a cycle pair with nef square-zero boundary, distinct components have distinct Picard
classes. -/
theorem primeDivisorClass_boundaryPrime_injective (P : CyclePair k n) (h : P.IsNefSquareZero) :
    Function.Injective (fun j ↦ LineBundleClass.primeDivisorClass (P.boundaryPrime j)) :=
  P.toNumberedSurfacePair.primeDivisorClass_boundaryPrime_injective_of_nef_square_zero
    h.isNef h.self_intersection_eq_zero

/-- Any cycle pair with trivial boundary orthogonal complement `D^⊥ = 0` is root-free. -/
theorem isRootFree_of_boundaryOrthogonal_eq_bot (P : CyclePair k n)
    (hbot : P.boundaryOrthogonal = ⊥) : P.IsRootFree :=
  P.isRootFree_def.mpr fun q hdisj ↦
    (P.not_disjoint_boundary_of_boundaryOrthogonal_eq_bot hbot q hdisj).elim

/-- On a cycle pair with nef square-zero boundary, the total boundary class `δ = [D]` lies in
`D^⊥`. -/
theorem boundaryLineBundleClass_mem_boundaryOrthogonal_of_isNefSquareZero (P : CyclePair k n)
    (h : P.IsNefSquareZero) :
    Additive.ofMul P.boundaryLineBundleClass ∈ P.boundaryOrthogonal :=
  (P.isEffectiveCartier_boundaryIdeal.effectiveCartierClass_mem_boundaryOrthogonal_iff_of_isNef
    h.isNef).mpr h.self_intersection_eq_zero

/-- On a cycle pair with nef square-zero boundary, the total boundary class has intersection zero
with every boundary component: `D · D_j = 0`. -/
theorem classIntersectionNumber_boundary_boundaryPrime_eq_zero_of_isNefSquareZero
    (P : CyclePair k n) (h : P.IsNefSquareZero) (j : ZMod n) :
    Chow.classIntersectionNumber k P.surface P.boundaryLineBundleClass
      (LineBundleClass.primeDivisorClass (P.boundaryPrime j)) = 0 := by
  have hmem := (P.mem_boundaryOrthogonal_iff _).mp
    (P.boundaryLineBundleClass_mem_boundaryOrthogonal_of_isNefSquareZero h) j
  rw [Chow.classIntersectionNumber_comm]
  simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul] using hmem

/-- A cycle pair has nef square-zero boundary (`D` nef and `D² = 0`) if and only if `D · D_j = 0`
for every numbered boundary component `D_j`. -/
theorem isNefSquareZero_iff_forall_boundaryPrime_eq_zero (P : CyclePair k n) :
    P.IsNefSquareZero ↔
      ∀ j : ZMod n, Chow.classIntersectionNumber k P.surface P.boundaryLineBundleClass
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j)) = 0 := by
  refine ⟨fun h j ↦ P.classIntersectionNumber_boundary_boundaryPrime_eq_zero_of_isNefSquareZero h j,
    fun hzero ↦ ?_⟩
  rw [P.isNefSquareZero_def]
  have hnef : P.boundaryLineBundleClass.IsNef k (P.surface ↘ S) := by
    rw [P.isEffectiveCartier_boundaryIdeal.isNef_inv_mk_toInvertibleSheaf_iff
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (P.surface ↘ S) (n := 2))]
    intro q hq
    obtain ⟨j, rfl⟩ := (P.mem_range_boundaryPrime_iff q).mpr hq
    exact le_of_eq (hzero j).symm
  have hsq : Chow.classIntersectionNumber k P.surface
      P.boundaryLineBundleClass P.boundaryLineBundleClass = 0 := by
    have hsum : Chow.intersectionBilinForm k P.surface
        (Additive.ofMul P.boundaryLineBundleClass)
        (∑ j, Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) = 0 := by
      rw [LinearMap.BilinForm.sum_right]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul] using hzero j
    rw [← P.ofMul_boundaryLineBundleClass_eq_sum] at hsum
    simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul] using hsum
  exact ⟨hnef, hsq⟩

/-- On a nef square-zero cycle pair with a single nodal component (`n = 1`), the component has
self-intersection `0`. -/
theorem classIntersectionNumber_boundaryPrime_self_of_isNefSquareZero_of_eq_one
    (P : CyclePair k n) (h : P.IsNefSquareZero) (hn : n = 1) (j : ZMod n) :
    Chow.classIntersectionNumber k P.surface
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j))
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j)) = 0 := by
  subst hn
  rw [P.classIntersectionNumber_boundaryPrime h j j]
  have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [h1]

/-- On a nef square-zero cycle pair with `n ≥ 2` components, every boundary component is a
`(-2)`-curve. -/
theorem classIntersectionNumber_boundaryPrime_self_of_isNefSquareZero
    (P : CyclePair k n) (h : P.IsNefSquareZero) (hn : 2 ≤ n) (j : ZMod n) :
    Chow.classIntersectionNumber k P.surface
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j))
        (LineBundleClass.primeDivisorClass (P.boundaryPrime j)) = -2 := by
  rw [P.classIntersectionNumber_boundaryPrime h j j]
  have hne : (1 : ZMod n) ≠ 0 := by
    intro h1
    have hdvd : n ∣ 1 := by
      simpa using (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h1)
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
  have hadd : j ≠ j + 1 := fun he ↦ hne (by linear_combination -he)
  have hsub : j ≠ j - 1 := fun he ↦ hne (by linear_combination he)
  simp [hadd, hsub]

section AlgClosed

variable [IsAlgClosed k]

/-- The Picard group of a cycle pair over an algebraically closed field is finitely generated. -/
theorem finite_picard (P : CyclePair k n) :
    Module.Finite ℤ (Additive (LineBundleClass P.surface)) :=
  P.surface.finite_picard_of_isRationalOver k

/-- The Picard group of a cycle pair over an algebraically closed field is free over `ℤ`. -/
theorem free_picard (P : CyclePair k n) :
    Module.Free ℤ (Additive (LineBundleClass P.surface)) :=
  P.surface.free_picard_of_isRationalOver k

/-- Every cycle pair over an algebraically closed field has Picard rank at least `1`. -/
theorem one_le_finrank_picard (P : CyclePair k n) :
    1 ≤ Module.finrank ℤ (Additive (LineBundleClass P.surface)) := by
  let : Module.Free ℤ (Additive (LineBundleClass P.surface)) := P.free_picard
  let : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  obtain ⟨H, hH⟩ := Scheme.IsProjectiveOver.exists_isAmple k P.surface
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (P.surface ↘ S) (n := 2)
  have hpos := Chow.classIntersectionNumber_primeDivisorClass_pos_of_isAmple k hdim
    (P.boundaryPrime 0) hH
  have hne : Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime 0)) ≠ 0 := by
    intro h0
    have h1 : LineBundleClass.primeDivisorClass (P.boundaryPrime 0) = 1 :=
      Additive.ofMul.injective h0
    exact (ne_of_gt hpos) (by rw [h1, Chow.classIntersectionNumber_one_left])
  have : Nontrivial (Additive (LineBundleClass P.surface)) := ⟨⟨_, 0, hne⟩⟩
  exact Module.finrank_pos

/-- **Noether's formula for a cycle pair:** `rank Pic(Y) + D² = 10`. -/
theorem finrank_picard_add_boundary_self (P : CyclePair k n) :
    (Module.finrank ℤ (Additive (LineBundleClass P.surface)) : ℤ) +
      Chow.classIntersectionNumber k P.surface
        P.boundaryLineBundleClass P.boundaryLineBundleClass = 10 := by
  rw [← P.classIntersectionNumber_canonical_self]
  exact Chow.finrank_picard_add_canonical_square_of_isRationalOver k P.surface

/-- On every cycle pair over an algebraically closed field, `D² ≤ 9` (with equality on `ℙ²`). -/
theorem classIntersectionNumber_boundary_self_le_nine (P : CyclePair k n) :
    Chow.classIntersectionNumber k P.surface
      P.boundaryLineBundleClass P.boundaryLineBundleClass ≤ 9 := by
  have hnoether := P.finrank_picard_add_boundary_self
  have hrank : (1 : ℤ) ≤ (Module.finrank ℤ (Additive (LineBundleClass P.surface)) : ℤ) := by
    exact_mod_cast P.one_le_finrank_picard
  omega

/-- **Boundary complexity of a cycle pair** (Euler characteristic formula `e(U) = 12 - D² - n`):
over any algebraically closed field, `P` has boundary complexity `q` if and only if
`q = 12 - D² - n`. -/
theorem hasBoundaryComplexity_iff (P : CyclePair k n) (q : ℤ) :
    P.boundaryIdeal.HasBoundaryComplexity q ↔
      q = 12 - Chow.classIntersectionNumber k P.surface
        P.boundaryLineBundleClass P.boundaryLineBundleClass - (n : ℤ) := by
  let : Module.Finite ℤ (Additive (LineBundleClass P.surface)) := P.finite_picard
  rw [P.boundaryIdeal.hasBoundaryComplexity_iff_of_finite P.finite_boundaryPrimes,
    P.ncard_boundaryPrimes]
  have hnoether := P.finrank_picard_add_boundary_self
  omega

/-- Every log Calabi–Yau cycle pair over an algebraically closed field has boundary complexity
`12 - D² - n`. -/
theorem hasBoundaryComplexity (P : CyclePair k n) :
    P.boundaryIdeal.HasBoundaryComplexity
      (12 - Chow.classIntersectionNumber k P.surface
        P.boundaryLineBundleClass P.boundaryLineBundleClass - (n : ℤ)) :=
  (P.hasBoundaryComplexity_iff _).mpr rfl

/-- Every nef square-zero log Calabi–Yau cycle pair with `n` boundary components over an
algebraically closed field has boundary complexity `12 - n`. -/
theorem hasBoundaryComplexity_of_isNefSquareZero (P : CyclePair k n) (h : P.IsNefSquareZero) :
    P.boundaryIdeal.HasBoundaryComplexity (12 - (n : ℤ)) := by
  simpa only [h.self_intersection_eq_zero, sub_zero] using P.hasBoundaryComplexity

/-- Every nef square-zero cycle pair over an algebraically closed field has Picard rank `10`. -/
theorem finrank_picard_of_isNefSquareZero (P : CyclePair k n) (h : P.IsNefSquareZero) :
    Module.finrank ℤ (Additive (LineBundleClass P.surface)) = 10 := by
  have hnoether := P.finrank_picard_add_boundary_self
  rw [h.self_intersection_eq_zero, add_zero] at hnoether
  exact_mod_cast hnoether

/-- The Picard intersection pairing of a cycle pair over an algebraically closed field is
unimodular (a perfect pairing). -/
theorem isPerfPair_intersectionBilinForm (P : CyclePair k n) :
    (Chow.intersectionBilinForm k P.surface).IsPerfPair :=
  Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k P.surface

/-- The anticanonical boundary class `δ = [D]` is characteristic for the Picard intersection
pairing: `x² ≡ x · D (mod 2)` for every `x ∈ Pic(Y)`. -/
theorem isCharacteristic_boundaryLineBundleClass (P : CyclePair k n) :
    (Chow.intersectionBilinForm k P.surface).IsCharacteristic
      (Additive.ofMul P.boundaryLineBundleClass) := by
  rw [P.boundaryLineBundleClass_eq_canonical_inv, ofMul_inv]
  exact LinearMap.BilinForm.isCharacteristic_neg_iff.mpr
    ((Chow.intersectionBilinForm_def k P.surface) ▸
      Chow.isCharacteristic_canonicalBundle_of_isRationalOver k P.surface)

/-- Every class in the boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` has even self-intersection. -/
theorem even_self_intersection_of_mem_boundaryOrthogonal (P : CyclePair k n)
    {x : Additive (LineBundleClass P.surface)} (hx : x ∈ P.boundaryOrthogonal) :
    Even (Chow.intersectionBilinForm k P.surface x x) := by
  have hchar := (LinearMap.BilinForm.isCharacteristic_iff.mp
    P.isCharacteristic_boundaryLineBundleClass) x
  have hzero := P.intersectionBilinForm_boundary_eq_zero_of_mem_boundaryOrthogonal hx
  rw [hzero, zero_sub] at hchar
  obtain ⟨m, hm⟩ := hchar
  exact ⟨-m, by omega⟩

end AlgClosed

end CyclePair

namespace MarkedPair

variable [IsSepClosed k] {n : ℕ} [NeZero n]
  {L : Type v} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (M : MarkedPair k n B)

/-- The Gram matrix of a marked nef square-zero cycle is the negative cycle Laplacian.
The two nodes of a two-component boundary contribute separately. -/
theorem intersectionForm_boundaryClass
    (hnef : M.boundaryLineBundleClass.IsNef k (M.surface ↘ Spec (.of k)))
    (hsq : Chow.classIntersectionNumber k M.surface
      M.boundaryLineBundleClass M.boundaryLineBundleClass = 0)
    (i j : ZMod n) :
    B (M.boundaryClass i) (M.boundaryClass j) =
      (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) := by
  rw [← M.intersectionBilinForm_picardMarking, M.picardMarking_boundaryClass,
    M.picardMarking_boundaryClass, M.boundaryPrime_def, M.boundaryPrime_def]
  exact M.cycle.intersectionBilinForm_numberedPrime M.isEffectiveCartier_boundaryIdeal
    hnef hsq i j

/-- The marked classes distinguish the components of a nef square-zero boundary. -/
theorem boundaryClass_injective_of_nef_square_zero (M : MarkedPair k n B)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) M.boundaryLineBundleClass)
    (hsq : Chow.classIntersectionNumber k M.surface
      M.boundaryLineBundleClass M.boundaryLineBundleClass = 0) :
    Function.Injective (M.boundaryClass) := by
  intro i j hij
  have hclass := congrArg M.picardMarking hij
  rw [M.picardMarking_boundaryClass, M.picardMarking_boundaryClass] at hclass
  exact M.toNumberedSurfacePair.primeDivisorClass_boundaryPrime_injective_of_nef_square_zero
    hnef hsq (congrArg Additive.toMul hclass)

local notation "δ" => M.boundaryLineBundleClass
local notation "d" => M.boundaryClass

/-- The total class of a marked boundary is nef exactly when it pairs
nonnegatively with every numbered component in the Picard marking. -/
theorem isNef_iff_nonneg_boundaryClass :
    LineBundleClass.IsNef k (M.surface ↘ S) δ ↔ ∀ j, 0 ≤ B (∑ i, d i) (d j) := by
  have hpair (j : ZMod n) : B (∑ i, d i) (d j) = Chow.classIntersectionNumber k M.surface δ
      (LineBundleClass.primeDivisorClass (M.boundaryPrime j)) := by
    rw [← M.classIntersectionNumber_picardMarking, M.picardMarking_sum_boundaryClass,
      M.picardMarking_boundaryClass, toMul_ofMul, toMul_ofMul]
  rw [M.isEffectiveCartier_boundaryIdeal.isNef_inv_mk_toInvertibleSheaf_iff
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (M.surface ↘ S) (n := 2))]
  simp only [← M.mem_range_boundaryPrime_iff, Set.forall_mem_range, hpair]

/-- The total boundary is nef and square zero precisely when its marked sum pairs
nonnegatively with every component and has square zero. -/
theorem nef_square_zero_iff :
    (LineBundleClass.IsNef k (M.surface ↘ S) δ ∧
      Chow.classIntersectionNumber k M.surface δ δ = 0) ↔
    (∀ j, 0 ≤ B (∑ i, d i) (d j)) ∧ B (∑ j, d j) (∑ j, d j) = 0 := by
  have hsq := M.classIntersectionNumber_picardMarking (∑ j, d j) (∑ j, d j)
  rw [M.picardMarking_sum_boundaryClass, toMul_ofMul] at hsq
  rw [M.isNef_iff_nonneg_boundaryClass, hsq]

/-- For a marked anticanonical rational surface pair, `IsNefSquareZero` on the induced `CyclePair`
is tested directly by the lattice pairing on the marked boundary classes. -/
theorem isNefSquareZero_toCyclePair_iff [Scheme.IsRationalOver (M.surface ↘ S)]
    (hcan : LineBundleClass.mk M.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2)) :
    (M.toCyclePair hcan).IsNefSquareZero ↔
      (∀ j, 0 ≤ B (∑ i, d i) (d j)) ∧ B (∑ j, d j) (∑ j, d j) = 0 :=
  (M.toCyclePair hcan).isNefSquareZero_def.trans M.nef_square_zero_iff

/-- A nef boundary of square zero is orthogonal to all its components in the marking. -/
theorem sum_boundaryClass_mem_orthogonal
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) δ)
    (hsq : Chow.classIntersectionNumber k M.surface δ δ = 0) :
    (∑ j, d j) ∈ B.orthogonal (Submodule.span ℤ (Set.range d)) := by
  rw [← M.picardMarking_mem_boundaryOrthogonal_iff, M.picardMarking_sum_boundaryClass]
  have h := M.isEffectiveCartier_boundaryIdeal
  exact (h.effectiveCartierClass_mem_boundaryOrthogonal_iff_of_isNef hnef).mpr hsq

/-- The total reduced boundary is primitive, nef and square zero exactly when
the sum of the numbered classes satisfies the corresponding Picard lattice tests. -/
theorem primitive_nef_square_zero_iff :
    (IsPrimitive (Additive.ofMul δ) ∧ LineBundleClass.IsNef k (M.surface ↘ S) δ ∧
      Chow.classIntersectionNumber k M.surface δ δ = 0) ↔
    IsPrimitive (∑ j, d j) ∧ (∀ j, 0 ≤ B (∑ i, d i) (d j)) ∧
      B (∑ j, d j) (∑ j, d j) = 0 := by
  rw [M.nef_square_zero_iff, ← M.picardMarking_sum_boundaryClass, M.picardMarking.isPrimitive_iff]

/-- Equal numbered classes in a common Picard marking transport primitivity,
nefness and square zero of the total reduced boundary class. -/
theorem primitive_nef_square_zero_iff_of_boundaryClass_eq
    (M : MarkedPair k n B) (N : MarkedPair k n B)
    (hclass : ∀ j, M.boundaryClass j = N.boundaryClass j) :
    (TauCeti.IsPrimitive (Additive.ofMul M.boundaryLineBundleClass) ∧
      LineBundleClass.IsNef k (M.surface ↘ S) M.boundaryLineBundleClass ∧
      Chow.classIntersectionNumber k M.surface
        M.boundaryLineBundleClass M.boundaryLineBundleClass = 0) ↔
    (TauCeti.IsPrimitive (Additive.ofMul N.boundaryLineBundleClass) ∧
      LineBundleClass.IsNef k (N.surface ↘ S) N.boundaryLineBundleClass ∧
      Chow.classIntersectionNumber k N.surface
        N.boundaryLineBundleClass N.boundaryLineBundleClass = 0) := by
  rw [M.primitive_nef_square_zero_iff, N.primitive_nef_square_zero_iff, funext hclass]

/-- Given an isometry into an ambient bilinear space and a surjective
bilinear presentation of that space, the target conditions for the reduced
boundary can be checked on any lifts of its numbered components. -/
theorem primitive_nef_square_zero_iff_of_isometry
    (hB : Function.Surjective B.flip) {A V : Type*} [AddCommGroup A] [AddCommGroup V]
    {C : LinearMap.BilinForm ℤ A} {F : LinearMap.BilinForm ℤ V}
    (e : B →bᵢ C) (q : F →bᵢ C) (hq : Function.Surjective q)
    (a : ZMod n → V) (ha : ∀ j, q (a j) = e (d j)) :
    (IsPrimitive (Additive.ofMul δ) ∧ LineBundleClass.IsNef k (M.surface ↘ S) δ ∧
      Chow.classIntersectionNumber k M.surface δ δ = 0) ↔
    (∃ x, F (∑ j, a j) x = 1) ∧ (∀ j, 0 ≤ F (∑ i, a i) (a j)) ∧
      F (∑ j, a j) (∑ j, a j) = 0 := by
  have hsum : q (∑ j, a j) = e (∑ j, d j) := by
    simp only [map_sum, ha]
  have hprim : IsPrimitive (∑ j, d j) ↔ ∃ x, F (∑ j, a j) x = 1 := by
    rw [e.isPrimitive_iff_exists_apply_eq_one hB, ← hsum]
    simpa only [q.map_app] using (hq.exists (p := fun y ↦ C (q (∑ j, a j)) y = 1))
  have hnef (j : ZMod n) : F (∑ i, a i) (a j) = B (∑ i, d i) (d j) := by
    rw [← q.map_app, hsum, ha, e.map_app]
  have hsq : F (∑ j, a j) (∑ j, a j) = B (∑ j, d j) (∑ j, d j) := by
    rw [← q.map_app, hsum, e.map_app]
  rw [M.primitive_nef_square_zero_iff, hprim]
  simp only [hnef, hsq]

end MarkedPair

end QPainleve
