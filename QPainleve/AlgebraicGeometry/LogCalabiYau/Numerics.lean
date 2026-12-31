/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Chow.Ample
import QPainleve.AlgebraicGeometry.Chow.Boundary.Cycle
import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import QPainleve.LinearAlgebra.BilinearForm.Primitive
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.SmoothRationalCurve
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

/-!
# Numerical tests for marked boundaries

For a marked surface, nefness of the reduced boundary is tested by pairing
its total class with each numbered component. When pairing on the right represents every
linear functional, primitivity, nefness and square zero can all be tested on
representatives in a bilinear presentation of an ambient lattice.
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
    Function.Injective (fun j ↦ LineBundleClass.primeDivisorClass (P.boundaryPrime j)) := by
  intro i j hij
  exact P.boundaryPrime_injective
    (P.isEffectiveCartier_boundaryIdeal.primeDivisorClass_injOn_of_isPreconnected_of_isNef
      P.isConnected_support_boundaryIdeal.isPreconnected
      (P.isNefSquareZero_def.mp h).1 (P.isNefSquareZero_def.mp h).2
      ((P.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self i))
      ((P.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self j)) hij)

/-- If the boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` is trivial, then no prime divisor on
`P.surface` is disjoint from the boundary. -/
theorem _root_.QPainleve.NumberedSurfacePair.not_disjoint_boundary_of_boundaryOrthogonal_eq_bot
    (P : NumberedSurfacePair k n) (hbot : P.boundaryOrthogonal = ⊥)
    (q : CodimensionOnePoint P.surface) :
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

/-- Any cycle pair with trivial boundary orthogonal complement `D^⊥ = 0` is root-free. -/
theorem isRootFree_of_boundaryOrthogonal_eq_bot (P : CyclePair k n)
    (hbot : P.boundaryOrthogonal = ⊥) : P.IsRootFree :=
  P.isRootFree_def.mpr fun q hdisj ↦
    (P.not_disjoint_boundary_of_boundaryOrthogonal_eq_bot hbot q hdisj).elim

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
  have hconn := M.isConnected_support_boundaryIdeal.isPreconnected
  intro i j hij
  have hclass := congrArg M.picardMarking hij
  rw [M.picardMarking_boundaryClass, M.picardMarking_boundaryClass] at hclass
  apply M.boundaryPrime_injective
  exact M.isEffectiveCartier_boundaryIdeal.primeDivisorClass_injOn_of_isPreconnected_of_isNef
    hconn hnef hsq
    ((M.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self i))
    ((M.mem_range_boundaryPrime_iff _).mp (Set.mem_range_self j))
    (congrArg Additive.toMul hclass)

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
