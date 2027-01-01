/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.Nef.Cone
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Numerics
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import QPainleve.AlgebraicGeometry.Chow.Nef.Anticanonical
import QPainleve.AlgebraicGeometry.Chow.Nef.NumericalExceptional
import QPainleve.AlgebraicGeometry.Chow.NegativeCurve

/-!
# Negative curves, numerical exceptional classes, and the nef cone of a cycle pair

Packages Gross–Hacking–Keel Lemmas 2.13, 2.14, and 2.15 directly on `CyclePair` over an
algebraically closed field `k`:

* **Numerical exceptional classes** (GHK Lemma 2.13): a class `a` with `a² = -1` and
  `a · K_Y = -1` is effective iff `H · a > 0` for an ample class `H`; when `D` is nef square-zero,
  every class with `a² = -1` and `D · a = 1` is effective.
* **Negative curves off the boundary** (GHK Lemma 2.14): an integral curve off `D` has negative
  square iff it is a `(-1)`-curve with `D · C = 1` or a `(-2)`-curve of genus `0` disjoint from
  `D`; in particular `P.IsRootFree` is equivalent to having no prime divisor of square `-2` outside
  `D.support`.
* **Nef cone** (GHK Lemma 2.15): the real nef cone of `P.surface` is cut out inside the ample
  component of the positive cone by the numbered boundary components `P.boundaryPrime j`, the
  numerical `(-1)`-classes, and the internal `(-2)`-curves (with the last condition vacuous when
  `P.IsRootFree`). Any Picard isometry between root-free cycle pairs preserving the boundary
  components and an ample class preserves the nef cone.

## Main declarations

* `QPainleve.CyclePair.exists_effectiveWeilDivisor_iff_classIntersectionNumber_pos_of_isAmple`
  and `QPainleve.CyclePair.exists_effectiveCartier_of_isNefSquareZero_of_self_eq_neg_one`.
* `QPainleve.CyclePair.classIntersectionNumber_self_neg_iff`,
  `QPainleve.CyclePair.negativePrimeDivisorClass_cases`, and
  `QPainleve.CyclePair.isRootFree_iff_forall_not_mem_support`.
* `QPainleve.CyclePair.coe_nefCone_eq_closure_inter`,
  `QPainleve.CyclePair.coe_nefCone_eq_closure_inter_of_isRootFree`, and
  `QPainleve.CyclePair.image_nefCone_eq_of_isRootFree`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup QPainleve TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData
open scoped TensorProduct

universe u

namespace QPainleve.CyclePair

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] (P : CyclePair k n)

local notation "S" => Spec (CommRingCat.of k)
local notation "K(" X ")" => LineBundleClass.mk (Scheme.canonicalBundle k X 2)
local notation "b(" X ")" => Chow.classIntersectionNumber k X
local notation "B(" X ")" => Chow.realIntersectionBilinForm k X
local notation "ι" => (fun a : LineBundleClass _ ↦ (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul a)
local notation "c" => Chow.realPrimeDivisorClass k

/-- **GHK Lemma 2.13.** On a cycle pair, a class `a` with `a² = -1` and `a · K_Y = -1` is
represented by an effective Weil divisor if and only if `h · a > 0` for a given ample class `h`. -/
theorem exists_effectiveWeilDivisor_iff_classIntersectionNumber_pos_of_isAmple
    {a h : LineBundleClass P.surface} (hh : h.IsAmple)
    (hsq : b(P.surface) a a = -1) (hcan : b(P.surface) a K(P.surface) = -1) :
    (∃ E : SchemeWeilDivisor P.surface,
      0 ≤ E ∧ (Scheme.CartierDivisor.weilToLineBundleClassHom P.surface E).toMul = a) ↔
      0 < b(P.surface) h a :=
  LineBundleClass.exists_effectiveWeilDivisor_iff_classIntersectionNumber_pos_of_isAmple k hh hsq
    hcan P.isEffectiveCartier_boundaryIdeal P.anticanonical

/-- On a nef square-zero cycle pair, every class `a` with `a² = -1` and `D · a = 1` is represented
by an effective Cartier divisor. -/
theorem exists_effectiveCartier_of_isNefSquareZero_of_self_eq_neg_one
    (hnef : P.IsNefSquareZero) {a : LineBundleClass P.surface}
    (hsq : b(P.surface) a a = -1)
    (hdeg : b(P.surface) P.boundaryLineBundleClass a = 1) :
    ∃ (I : P.surface.IdealSheafData) (hI : I.IsEffectiveCartier),
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = a := by
  rw [P.boundaryLineBundleClass_eq_canonical_inv] at hdeg
  exact LineBundleClass.exists_effectiveCartier_of_isNef_anticanonical_of_self_eq_neg_one k hsq
    hdeg (by simpa only [← P.boundaryLineBundleClass_eq_canonical_inv] using hnef.isNef)
    (by simpa only [← P.boundaryLineBundleClass_eq_canonical_inv] using
      hnef.self_intersection_eq_zero)

/-- **GHK Lemma 2.14 (integral curves).** On a cycle pair, an integral curve `I` whose generic
point lies outside `D` has negative self-intersection if and only if either `I` is a `(-1)`-curve
with `D · I = 1` or `I` has genus `0`, self-intersection `-2`, and is disjoint from `D`. -/
theorem classIntersectionNumber_self_neg_iff {I : P.surface.IdealSheafData}
    [I.subscheme.IsCurveOver k] (hI : I.IsEffectiveCartier)
    (hproper : I.subschemeι (genericPoint I.subscheme) ∉ P.boundaryIdeal.support) :
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    b(P.surface) a a < 0 ↔
      (I.IsExceptionalCurveOfFirstKind ∧ b(P.surface) P.boundaryLineBundleClass a = 1) ∨
        (I.subscheme.genus k = 0 ∧ b(P.surface) a a = -2 ∧
          Disjoint (I.support : Set P.surface) P.boundaryIdeal.support) :=
  hI.classIntersectionNumber_self_neg_iff_of_anticanonical P.isEffectiveCartier_boundaryIdeal
    P.anticanonical hproper

/-- **GHK Lemma 2.14 (prime divisors).** Any prime divisor `p` off `D` with negative
self-intersection either has `p² = -1` and `p · K_Y = -1`, or has `p² = -2` and closure disjoint
from `D`. -/
theorem negativePrimeDivisorClass_cases (p : CodimensionOnePoint P.surface)
    (hp : b(P.surface) (primeDivisorClass p) (primeDivisorClass p) < 0)
    (hdis : (p : P.surface) ∉ P.boundaryIdeal.support) :
    (b(P.surface) (primeDivisorClass p) (primeDivisorClass p) = -1 ∧
      b(P.surface) (primeDivisorClass p) K(P.surface) = -1) ∨
    (b(P.surface) (primeDivisorClass p) (primeDivisorClass p) = -2 ∧
      Disjoint (closure {(p : P.surface)}) (P.boundaryIdeal.support : Set P.surface)) := by
  have hpreal : B(P.surface) (c p) (c p) < 0 := by
    rw [Chow.realPrimeDivisorClass_def, Chow.realIntersectionBilinForm_tmul, one_mul, one_mul,
      toMul_ofMul]
    exact_mod_cast hp
  rcases Chow.negativePrimeDivisorClass_cases k P.isEffectiveCartier_boundaryIdeal P.anticanonical
      p hpreal hdis with ⟨hsq, hK⟩ | ⟨hsq, hdisj⟩
  · left
    rw [Chow.realPrimeDivisorClass_def, Chow.realIntersectionBilinForm_tmul, one_mul, one_mul,
      toMul_ofMul] at hsq hK
    exact ⟨by exact_mod_cast hsq, by exact_mod_cast hK⟩
  · right
    rw [Chow.realPrimeDivisorClass_def, Chow.realIntersectionBilinForm_tmul, one_mul, one_mul,
      toMul_ofMul] at hsq
    rw [coe_support_vanishingIdeal] at hdisj
    exact ⟨by exact_mod_cast hsq, hdisj⟩

/-- On a cycle pair over an algebraically closed field, root-freeness (no prime divisor disjoint
from `D` has square `-2`) is equivalent to having no prime divisor outside `D` of square `-2`. -/
theorem isRootFree_iff_forall_not_mem_support :
    P.IsRootFree ↔
      ∀ p : CodimensionOnePoint P.surface, (p : P.surface) ∉ P.boundaryIdeal.support →
        b(P.surface) (primeDivisorClass p) (primeDivisorClass p) ≠ -2 := by
  refine ⟨fun hroot p hp hsq ↦ ?_, fun h ↦ P.isRootFree_def.mpr fun p hdisj ↦ h p fun hmem ↦
    Set.disjoint_left.mp hdisj (subset_closure (Set.mem_singleton _)) hmem⟩
  exact hp (Chow.mem_boundary_of_primeDivisorClass_self_eq_neg_two k
    P.isEffectiveCartier_boundaryIdeal P.anticanonical (P.isRootFree_def.mp hroot) p hsq)

section RealNefCone

variable [TopologicalSpace (ℝ ⊗[ℤ] Additive (LineBundleClass P.surface))]
  [IsModuleTopology ℝ (ℝ ⊗[ℤ] Additive (LineBundleClass P.surface))]

local instance : Module.Finite ℤ (Additive (LineBundleClass P.surface)) :=
  P.finite_picard

local instance : IsTopologicalAddGroup (ℝ ⊗[ℤ] Additive (LineBundleClass P.surface)) :=
  IsModuleTopology.isTopologicalAddGroup ℝ _

local instance : T2Space (ℝ ⊗[ℤ] Additive (LineBundleClass P.surface)) :=
  TauCeti.ModuleTopology.t2Space (Module.Free.chooseBasis ℝ _)

/-- **GHK Lemma 2.15.** The real nef cone of a cycle pair is the closure of the set of classes in
the ample component of the positive cone pairing nonnegatively with every numbered boundary
component `P.boundaryPrime j`, every numerical `(-1)`-class of positive ample degree, and every
prime divisor of square `-2` outside the boundary. -/
theorem coe_nefCone_eq_closure_inter {h : LineBundleClass P.surface} (hh : h.IsAmple) :
    (Chow.nefCone k (X := P.surface) : Set (ℝ ⊗[ℤ] Additive (LineBundleClass P.surface))) =
      closure (connectedComponentIn {x | 0 < (B(P.surface)).toQuadraticMap x} (ι h) ∩
        {x | (∀ j : ZMod n, 0 ≤ B(P.surface) x (c (P.boundaryPrime j))) ∧
          (∀ a : LineBundleClass P.surface, b(P.surface) a a = -1 →
            b(P.surface) a K(P.surface) = -1 → 0 < b(P.surface) h a →
            0 ≤ B(P.surface) x (ι a)) ∧
          (∀ p : CodimensionOnePoint P.surface, (p : P.surface) ∉ P.boundaryIdeal.support →
            B(P.surface) (c p) (c p) = -2 → 0 ≤ B(P.surface) x (c p))}) := by
  rw [Chow.coe_nefCone_eq_closure_inter_anticanonical k P.isEffectiveCartier_boundaryIdeal
    P.anticanonical hh]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← P.mem_range_boundaryPrime_iff,
    Set.forall_mem_range]

/-- **Nef cone of a root-free cycle pair.** When `P` has no internal `(-2)`-curves, its real nef
cone is the closure of `C⁺⁺_D` (cut out inside the ample component of the positive cone by the
numbered boundary components and the numerical `(-1)`-classes alone). -/
theorem coe_nefCone_eq_closure_inter_of_isRootFree (hroot : P.IsRootFree)
    {h : LineBundleClass P.surface} (hh : h.IsAmple) :
    (Chow.nefCone k (X := P.surface) : Set (ℝ ⊗[ℤ] Additive (LineBundleClass P.surface))) =
      closure (connectedComponentIn {x | 0 < (B(P.surface)).toQuadraticMap x} (ι h) ∩
        {x | (∀ j : ZMod n, 0 ≤ B(P.surface) x (c (P.boundaryPrime j))) ∧
          (∀ a : LineBundleClass P.surface, b(P.surface) a a = -1 →
            b(P.surface) a K(P.surface) = -1 → 0 < b(P.surface) h a →
            0 ≤ B(P.surface) x (ι a))}) := by
  rw [P.coe_nefCone_eq_closure_inter hh]
  congr 1
  ext x
  have hne : ∀ p : CodimensionOnePoint P.surface, (p : P.surface) ∉ P.boundaryIdeal.support →
      B(P.surface) (c p) (c p) ≠ -2 :=
    Chow.prime_self_intersection_ne_neg_two_off_boundary k P.isEffectiveCartier_boundaryIdeal
      P.anticanonical (P.isRootFree_def.mp hroot)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun p hp hsq ↦ (hne p hp hsq).elim⟩⟩

/-- A Picard isometry between root-free cycle pairs matching the numbered boundary classes up to a
dihedral action and carrying one ample class to an ample class identifies their real nef cones. -/
theorem image_nefCone_eq_of_isRootFree (Q : CyclePair k n)
    [TopologicalSpace (ℝ ⊗[ℤ] Additive (LineBundleClass Q.surface))]
    [IsModuleTopology ℝ (ℝ ⊗[ℤ] Additive (LineBundleClass Q.surface))]
    (hrootP : P.IsRootFree) (hrootQ : Q.IsRootFree) (act : DihedralGroup n)
    (e : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k Q.surface))
    (hclass : ∀ j : ZMod n,
      e (Additive.ofMul (primeDivisorClass (P.boundaryPrime j))) =
        Additive.ofMul (primeDivisorClass (Q.boundaryPrime (cycleVertexPerm act j))))
    {h : LineBundleClass P.surface} (hh : h.IsAmple)
    (hhe : (e (Additive.ofMul h)).toMul.IsAmple) :
    letI : Module.Finite ℤ (Additive (LineBundleClass Q.surface)) := Q.finite_picard
    letI : IsTopologicalAddGroup (ℝ ⊗[ℤ] Additive (LineBundleClass Q.surface)) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI : T2Space (ℝ ⊗[ℤ] Additive (LineBundleClass Q.surface)) :=
      TauCeti.ModuleTopology.t2Space (Module.Free.chooseBasis ℝ _)
    (e.baseChange ℝ) '' (Chow.nefCone k (X := P.surface) : Set _) =
      Chow.nefCone k (X := Q.surface) := by
  -- Step 1: match total boundary and canonical classes from the permuted boundary components.
  have hD : e (Additive.ofMul P.boundaryLineBundleClass) =
      Additive.ofMul Q.boundaryLineBundleClass := by
    rw [P.ofMul_boundaryLineBundleClass_eq_sum, Q.ofMul_boundaryLineBundleClass_eq_sum, map_sum]
    simp only [hclass]
    exact Equiv.sum_comp (cycleVertexPerm act) fun j ↦
      Additive.ofMul (primeDivisorClass (Q.boundaryPrime j))
  have hK : (e (Additive.ofMul K(P.surface))).toMul = K(Q.surface) := by
    have hK' : e (Additive.ofMul K(P.surface)) = Additive.ofMul K(Q.surface) := by
      have hp : Additive.ofMul K(P.surface) = -Additive.ofMul P.boundaryLineBundleClass := by
        rw [P.boundaryLineBundleClass_eq_canonical_inv, ofMul_inv, neg_neg]
      have hq : Additive.ofMul K(Q.surface) = -Additive.ofMul Q.boundaryLineBundleClass := by
        rw [Q.boundaryLineBundleClass_eq_canonical_inv, ofMul_inv, neg_neg]
      rw [hp, hq, map_neg, hD]
    exact congrArg Additive.toMul hK'
  -- Step 2: identify the real sets of boundary prime classes under `e ⊗ ℝ`.
  have hbound :
      (e.baseChange ℝ) '' ((c) '' {p : CodimensionOnePoint P.surface |
          (p : P.surface) ∈ P.boundaryIdeal.support}) =
        (c) '' {q : CodimensionOnePoint Q.surface |
          (q : Q.surface) ∈ Q.boundaryIdeal.support} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, ← P.mem_range_boundaryPrime_iff,
      ← Q.mem_range_boundaryPrime_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨p, ⟨j, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Q.boundaryPrime (cycleVertexPerm act j), ⟨cycleVertexPerm act j, rfl⟩, ?_⟩
      rw [Chow.realPrimeDivisorClass_def, Chow.realPrimeDivisorClass_def,
        e.baseChange_tmul, hclass]
    · rintro ⟨q, ⟨j, rfl⟩, rfl⟩
      refine ⟨c (P.boundaryPrime ((cycleVertexPerm act).symm j)),
        ⟨P.boundaryPrime ((cycleVertexPerm act).symm j), ⟨(cycleVertexPerm act).symm j, rfl⟩, rfl⟩,
        ?_⟩
      rw [Chow.realPrimeDivisorClass_def, Chow.realPrimeDivisorClass_def,
        e.baseChange_tmul, hclass, Equiv.apply_symm_apply]
  exact Chow.image_nefCone_eq_of_anticanonical k P.isEffectiveCartier_boundaryIdeal P.anticanonical
    Q.isEffectiveCartier_boundaryIdeal Q.anticanonical hh e hhe hK hbound
    (Chow.prime_self_intersection_ne_neg_two_off_boundary k P.isEffectiveCartier_boundaryIdeal
      P.anticanonical (P.isRootFree_def.mp hrootP))
    (Chow.prime_self_intersection_ne_neg_two_off_boundary k Q.isEffectiveCartier_boundaryIdeal
      Q.anticanonical (Q.isRootFree_def.mp hrootQ))

end RealNefCone

end QPainleve.CyclePair
