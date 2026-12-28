/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Support
public import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
public import QPainleve.AlgebraicGeometry.SurfacePair.Basic

import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.AlgebraicGeometry.Curves.Node.Cartier
import QPainleve.AlgebraicGeometry.Curves.Node.Period.Isometry
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

/-!
# Boundary geometry of surface pairs

Isomorphisms transport Cartier boundaries and their classes. A numbering identifies
the prime components, and a Picard marking expresses their classes and orthogonal
complement in a fixed lattice.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Order TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

universe u v w

namespace QPainleve

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

namespace SurfacePair

variable {M N : SurfacePair k}

/-- Picard pullback along an isomorphism of surface pairs takes the line-bundle
class of the total target boundary to that of the total source boundary. -/
theorem pullback_boundaryLineBundleClass (e : M.pair ≅ N.pair)
    (hM : M.boundaryIdeal.IsEffectiveCartier) (hN : N.boundaryIdeal.IsEffectiveCartier) :
    LineBundleClass.pullback (surfaceIso e).hom classOf(hN) = classOf(hM) := by
  let hc := hN.comap (surfaceIso e).hom
  rw [LineBundleClass.pullback_inv, hN.pullback_mk_toInvertibleSheaf hc,
    LineBundleClass.mk_toInvertibleSheaf_congr hc hM
      (comap_boundaryIdeal_surfaceIso e)]

/-- A surface pair isomorphism transports a Cartier boundary with nef class of
self-intersection zero to a boundary with the same properties. -/
theorem exists_nef_square_zero_boundary_of_pairIso
    (f : M.pair ≅ N.pair) (h : M.boundaryIdeal.IsEffectiveCartier)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) classOf(h))
    (hsq : Chow.classIntersectionNumber k M.surface classOf(h) classOf(h) = 0) :
    ∃ h' : N.boundaryIdeal.IsEffectiveCartier, LineBundleClass.IsNef k (N.surface ↘ S) classOf(h') ∧
      Chow.classIntersectionNumber k N.surface classOf(h') classOf(h') = 0 := by
  let e := surfaceIso f.symm
  let : e.hom.IsOver S := inferInstanceAs ((surfaceIso f.symm).hom.IsOver S)
  have h' : N.boundaryIdeal.IsEffectiveCartier :=
    comap_boundaryIdeal_surfaceIso f.symm ▸ h.comap (surfaceIso f.symm).hom
  have hclass : LineBundleClass.pullback e.hom classOf(h) = classOf(h') :=
    pullback_boundaryLineBundleClass f.symm h' h
  let : Smooth (M.surface ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  refine ⟨h', ?_, ?_⟩
  · rw [← hclass]
    simpa only [comp_over] using hnef.pullback e.hom
  · rw [← hclass, Chow.classIntersectionNumber_pullback_of_isIso, hsq]

variable (P : SurfacePair k) [PrestableFamily (P.boundary ↘ Spec (.of k))]

/-- The closed nodal boundary of a surface defines an effective Cartier ideal. -/
theorem isEffectiveCartier_boundaryIdeal : P.boundaryIdeal.IsEffectiveCartier := by
  let : CompactSpace P.boundary := QuasiCompact.compactSpace_of_compactSpace (P.boundary ↘ S)
  apply P.pair.hom.left.isEffectiveCartier_ker_of_atWorstNodalOfRelativeDimensionOne
    (k := k)
  rw [comp_over]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne

/-- The line bundle of the total boundary divisor on the ambient surface. -/
abbrev boundaryLineBundleClass : LineBundleClass P.surface :=
  classOf(P.isEffectiveCartier_boundaryIdeal)

/-- The subscheme cut out by the ideal of a prestable boundary is prestable. -/
instance prestable_boundaryImage : PrestableFamily (P.boundaryIdeal.subscheme ↘ Spec (.of k)) := by
  have h : P.boundaryImageIso.hom ≫ (P.boundaryIdeal.subscheme ↘ Spec (.of k)) =
      (P.boundary ↘ Spec (.of k)) := HomIsOver.comp_over
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
    P.boundaryImageIso.hom _).mp (by rw [h]; infer_instance)

/-- The support of a prestable boundary is connected. -/
theorem isConnected_support_boundaryIdeal :
    _root_.IsConnected (P.boundaryIdeal.support : Set P.surface) := by
  let : ConnectedSpace P.boundaryIdeal.subscheme :=
    GeometricallyConnected.connectedSpace_of_subsingleton (P.boundaryIdeal.subscheme ↘ S)
  simpa only [range_subschemeι] using isConnected_range P.boundaryIdeal.subschemeι.continuous

/-- The subscheme of a prestable boundary is at worst nodal over the ground field. -/
theorem boundaryIdeal_nodal :
    AtWorstNodalOfRelativeDimensionOne (P.boundaryIdeal.subschemeι ≫ (P.surface ↘ S)) := by
  rw [← over_eq_subschemeι_comp]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne

end SurfacePair

variable [IsSepClosed k] {n : ℕ} [NeZero n]

namespace NumberedSurfacePair

open SurfacePair

variable (M : NumberedSurfacePair k n) {N : NumberedSurfacePair k n}

variable (P : NumberedSurfacePair k n)

/-- The cycle numbering transported to the subscheme cut out by the boundary ideal. -/
def imageCycle :
    NodalCycleNumbering (Empty.elim : Empty → (P.boundaryIdeal.subscheme ↘ S).smoothLocus) n :=
  P.boundaryImageIso.mapNodalCycleNumbering P.cycle

/-- Transport to the boundary subscheme preserves the numbered branches. -/
@[simp]
theorem boundaryCycleAction_boundaryImageIso :
    P.boundaryImageIso.boundaryCycleAction P.cycle (imageCycle P) = 1 := by
  exact P.boundaryImageIso.boundaryCycleAction_mapNodalCycleNumbering P.cycle

/-- The transported component has the same generic point in the ambient surface. -/
theorem imageCycle_genericPoint (j : ZMod n) :
    P.boundaryIdeal.subschemeι ((imageCycle P).componentGenericPoint j) =
      P.pair.hom.left (P.cycle.componentGenericPoint j) := by
  have h := P.boundaryImageIso.apply_componentGenericPoint P.cycle (imageCycle P) j
  rw [boundaryCycleAction_boundaryImageIso, map_one, Equiv.Perm.one_apply] at h
  rw [← h, ← Scheme.Hom.comp_apply, boundaryImageIso_hom_comp]

/-- The ambient codimension-one point of the numbered component of a Cartier boundary. -/
def boundaryPrime (j : ZMod n) :
    CodimensionOnePoint M.surface :=
  M.boundaryIdeal.boundaryPrimeEmbedding
    (M.imageCycle.boundaryPrimeEquiv M.isEffectiveCartier_boundaryIdeal j)

/-- On underlying points the boundary prime is the image of the component's generic point. -/
@[simp]
theorem coe_boundaryPrime (j : ZMod n) :
    (M.boundaryPrime j : M.surface) = M.pair.hom.left (M.cycle.componentGenericPoint j) := by
  rw [boundaryPrime, coe_boundaryPrimeEmbedding,
    NodalCycleNumbering.boundaryPrimeEquiv_apply_val, M.imageCycle_genericPoint]

/-- Under a pair isomorphism, the ambient prime follows the forward dihedral action. -/
theorem map_boundaryPrime (e : M.pair ≅ N.pair) (j : ZMod n) :
    CodimensionOnePoint.mapOfIsOpenImmersion (surfaceIso e).hom (M.boundaryPrime j) =
      N.boundaryPrime
        (cycleVertexPerm ((boundaryIso e).boundaryCycleAction M.cycle N.cycle) j) := by
  apply Subtype.ext
  simp only [CodimensionOnePoint.coe_mapOfIsOpenImmersion, coe_boundaryPrime]
  rw [← Scheme.Hom.comp_apply, ← boundaryIso_hom_comp, Scheme.Hom.comp_apply]
  exact congrArg N.pair.hom.left ((boundaryIso e).apply_componentGenericPoint M.cycle N.cycle j)

/-- The two numberings of the ambient boundary primes agree after identifying the
numbered boundary with its image subscheme. -/
@[simp]
theorem boundaryPrimeEmbedding_imageCycle (j : ZMod n) :
    P.boundaryIdeal.boundaryPrimeEmbedding
      (P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal j) = P.boundaryPrime j :=
  (rfl)

/-- Distinct labels give distinct ambient prime divisors. -/
theorem boundaryPrime_injective : Function.Injective P.boundaryPrime :=
  P.boundaryIdeal.boundaryPrimeEmbedding.injective.comp
    (P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal).injective

/-- The numbering enumerates exactly the prime divisors supported on the boundary. -/
theorem mem_range_boundaryPrime_iff (x : CodimensionOnePoint P.surface) :
    x ∈ Set.range P.boundaryPrime ↔ (x : P.surface) ∈ P.boundaryIdeal.support := by
  let e := P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal
  change x ∈ Set.range (P.boundaryIdeal.boundaryPrimeEmbedding ∘ e) ↔ _
  rw [e.surjective.range_comp, range_boundaryPrimeEmbedding]
  exact Iff.rfl

/-- The two numbered prime divisors meet exactly at the nodes joining their labels. -/
theorem closure_boundaryPrime_inter_of_ne {a b : ZMod n} (hab : a ≠ b) :
    closure {(P.boundaryPrime a : P.surface)} ∩ closure {(P.boundaryPrime b : P.surface)} =
      P.imageCycle.ambientNode '' {e | (e = a ∧ b = a + 1) ∨ (e = b ∧ a = b + 1)} := by
  simpa only [boundaryPrime, coe_boundaryPrimeEmbedding] using
    P.imageCycle.closure_boundaryPrime_inter_of_ne P.isEffectiveCartier_boundaryIdeal hab

variable {P} {Q : NumberedSurfacePair k n}

/-- Transport to the image subschemes preserves the entire action on the numbered branches. -/
@[simp]
theorem imagePairIso_boundaryAction (e : P.pair ≅ Q.pair) :
    (imagePairIso e).boundaryCycleAction P.imageCycle Q.imageCycle =
      (boundaryIso e).boundaryCycleAction P.cycle Q.cycle := by
  let : (P.boundaryImageIso ≪≫ imagePairIso e).hom.IsOver S :=
    inferInstanceAs ((P.boundaryImageIso.hom ≫ (imagePairIso e).hom).IsOver S)
  let : (boundaryIso e ≪≫ Q.boundaryImageIso).hom.IsOver S :=
    inferInstanceAs (((boundaryIso e).hom ≫ Q.boundaryImageIso.hom).IsOver S)
  have h := (P.boundaryImageIso ≪≫ imagePairIso e).boundaryCycleAction_congr
    P.cycle Q.imageCycle _ (boundaryImageIso_trans_imagePairIso e)
  rwa [Iso.boundaryCycleAction_trans _ _ P.imageCycle,
    Iso.boundaryCycleAction_trans (boundaryIso e) _ Q.cycle,
    boundaryCycleAction_boundaryImageIso, boundaryCycleAction_boundaryImageIso, one_mul,
    mul_one] at h

end NumberedSurfacePair

variable {L₀ : Type v} [AddCommGroup L₀] {B₀ : LinearMap.BilinForm ℤ L₀}

namespace MarkedPair

variable (M : MarkedPair k n B₀)

/-- The class of the numbered prime divisor in the fixed Picard marking. -/
def boundaryClass (j : ZMod n) : L₀ :=
  M.picardMarking.symm (Additive.ofMul (LineBundleClass.primeDivisorClass (M.boundaryPrime j)))

/-- The Picard marking sends the numbered boundary class to the class of its prime divisor. -/
@[simp]
theorem picardMarking_boundaryClass (j : ZMod n) :
    M.picardMarking (M.boundaryClass j) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (M.boundaryPrime j)) := by
  simp [boundaryClass]

/-- A marked Picard pullback takes each numbered boundary class to the class
at the inverse image of that component under the induced action on branches. -/
theorem picard_boundaryClass {L₁ : Type w} [AddCommGroup L₁] {B₁ : LinearMap.BilinForm ℤ L₁}
    {N : MarkedPair k n B₁} {I : B₁.IsometryEquiv B₀} (e : M.pair ≅ N.pair)
    (hpic : ∀ a, M.picardMarking (I a) =
      Additive.ofMul (LineBundleClass.pullback (SurfacePair.surfaceIso e).hom
        (N.picardMarking a).toMul))
    (j : ZMod n) :
    I (N.boundaryClass j) = M.boundaryClass
      (cycleVertexPerm ((SurfacePair.boundaryIso e).boundaryCycleAction M.cycle N.cycle)⁻¹ j) := by
  let g := (SurfacePair.boundaryIso e).boundaryCycleAction M.cycle N.cycle
  have hprime := M.map_boundaryPrime e (cycleVertexPerm g⁻¹ j)
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at hprime
  apply M.picardMarking.injective
  rw [hpic, N.picardMarking_boundaryClass, M.picardMarking_boundaryClass, toMul_ofMul]
  exact congrArg Additive.ofMul (hprime ▸
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
      (SurfacePair.surfaceIso e).hom (M.boundaryPrime (cycleVertexPerm g⁻¹ j)))

variable {P : MarkedPair k n B₀}

/-- In the Picard marking the sum of the numbered boundary classes is the
class of the reduced Cartier boundary. -/
theorem picardMarking_sum_boundaryClass (P : MarkedPair k n B₀) :
    P.picardMarking (∑ j, P.boundaryClass j) =
      Additive.ofMul P.boundaryLineBundleClass := by
  let : IsReduced P.boundaryIdeal.subscheme :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := P.boundaryIdeal.subscheme ↘ S)).isReduced
  rw [map_sum]
  simpa only [P.picardMarking_boundaryClass, Function.Embedding.coeFn_mk] using
    (P.isEffectiveCartier_boundaryIdeal.ofMul_inv_toInvertibleSheaf_eq_sum_primeDivisorClass
      ⟨P.boundaryPrime, P.boundaryPrime_injective⟩
      (fun x ↦ (P.mem_range_boundaryPrime_iff x).symm)).symm

/-- The marked classes distinguish the components of a nef square-zero boundary. -/
theorem boundaryClass_injective_of_nef_square_zero (M : MarkedPair k n B₀)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) M.boundaryLineBundleClass)
    (hsq : let δ := M.boundaryLineBundleClass
      Chow.classIntersectionNumber k M.surface δ δ = 0) :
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

/-- The Picard marking identifies the orthogonal to the numbered boundary classes with
the geometric boundary orthogonal. -/
theorem picardMarking_mem_boundaryOrthogonal_iff (P : MarkedPair k n B₀) (x : L₀) :
    P.picardMarking x ∈ P.boundaryIdeal.boundaryOrthogonal k ↔
      x ∈ B₀.orthogonal (Submodule.span ℤ (Set.range P.boundaryClass)) := by
  refine Iff.trans (P.imageCycle.mem_boundaryOrthogonal_iff P.isEffectiveCartier_boundaryIdeal
    (P.picardMarking x)) ?_
  simp only [P.boundaryPrimeEmbedding_imageCycle, ← P.picardMarking_boundaryClass,
    P.intersectionBilinForm_picardMarking, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span, Set.forall_mem_range]

/-- The Picard marking restricts to the orthogonal of the numbered boundary classes. -/
def boundaryOrthogonalMarking (P : MarkedPair k n B₀) :
    B₀.orthogonal (Submodule.span ℤ (Set.range P.boundaryClass)) ≃ₗ[ℤ]
      P.boundaryIdeal.boundaryOrthogonal k := by
  exact P.picardMarking.ofSubmodules _ _
    (Submodule.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := P.picardMarking.surjective x
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
        P.picardMarking_mem_boundaryOrthogonal_iff])

/-- The restricted marking acts by the Picard marking on the underlying classes. -/
@[simp]
theorem coe_boundaryOrthogonalMarking_apply
    (x : B₀.orthogonal (Submodule.span ℤ (Set.range P.boundaryClass))) :
    (P.boundaryOrthogonalMarking x).val = P.picardMarking x.val :=
  LinearEquiv.ofSubmodules_apply _ _ x

end MarkedPair

end QPainleve
