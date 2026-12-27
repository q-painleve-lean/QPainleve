/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Support
public import QPainleve.AlgebraicGeometry.Curves.Node.GenericPoint
public import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Primes
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import QPainleve.Geometry.Toric.Fan.Picard.WeightedBoundary
public import QPainleve.SignedClusterModularGroup.Boundary.Isometry
public import QPainleve.SignedClusterModularGroup.Realization.Agreement
public import QPainleve.SignedClusterModularGroup.Realization.Basic
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.AlgebraicGeometry.Curves.Node.BoundaryRestriction
import QPainleve.AlgebraicGeometry.Curves.Node.Cartier
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
import QPainleve.LinearAlgebra.BilinearForm.Isometry
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

/-!
# Boundary classes of geometric realizations

The generic points of a numbered nodal Cartier boundary give prime divisor classes
in the marked Picard lattice. A pair isomorphism acts forward on those points and
pulls their classes back along the inverse permutation. Thus a geometric realization
between fibers of a fixed boundary marking gives a signed boundary isometry, or a
boundary rotation when the action preserves orientation.

The pullback calculation uses `LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion`
on the ambient surface isomorphism. The pullback along a toric contraction gives
the total boundary class in terms of its multiplicities along the strict toric rays.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Order TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

universe u

namespace QPainleve.SignedClusterModularGroup

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

namespace SurfacePair

variable (P : SurfacePair k)

/-- The specified closed boundary identifies with the subscheme cut out by its ideal. -/
def boundaryImageIso : P.boundary ≅ P.boundaryIdeal.subscheme :=
  asIso P.pair.hom.left.toImage

@[reassoc]
theorem boundaryImageIso_hom_comp :
    P.boundaryImageIso.hom ≫ P.boundaryIdeal.subschemeι = P.pair.hom.left :=
  P.pair.hom.left.toImage_imageι

instance :
    P.boundaryImageIso.hom.IsOver (Spec (.of k)) := by
  constructor
  rw [over_eq_subschemeι_comp, boundaryImageIso_hom_comp_assoc]
  exact Over.w P.pair.hom

variable {P} {Q : SurfacePair k}

/-- A surface pair isomorphism induces an isomorphism of the subschemes cut out by the
boundary ideals. -/
def imagePairIso (e : P.pair ≅ Q.pair) : P.boundaryIdeal.subscheme ≅ Q.boundaryIdeal.subscheme :=
  P.boundaryImageIso.symm ≪≫ (boundaryIso e ≪≫ Q.boundaryImageIso)

instance (e : P.pair ≅ Q.pair) : (imagePairIso e).hom.IsOver S :=
  inferInstanceAs ((P.boundaryImageIso.inv ≫ (boundaryIso e).hom ≫
    Q.boundaryImageIso.hom).IsOver S)

/-- The induced isomorphism commutes with the inclusions into the ambient surfaces. -/
theorem imagePairIso_hom_comp (e : P.pair ≅ Q.pair) :
    (imagePairIso e).hom ≫ Q.boundaryIdeal.subschemeι
      = P.boundaryIdeal.subschemeι ≫ (surfaceIso e).hom := by
  apply (cancel_epi P.boundaryImageIso.hom).mp
  simpa only [imagePairIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    boundaryImageIso_hom_comp_assoc, boundaryImageIso_hom_comp] using
      boundaryIso_hom_comp e

end SurfacePair

variable [IsSepClosed k] {n : ℕ} [NeZero n]

local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

namespace NumberedSurfacePair

open SurfacePair

variable (M : NumberedSurfacePair k n) {N : NumberedSurfacePair k n}

/-- The closed nodal boundary of a numbered surface defines an effective Cartier ideal. -/
theorem isEffectiveCartier_boundaryIdeal : M.boundaryIdeal.IsEffectiveCartier := by
  let : CompactSpace M.boundary := QuasiCompact.compactSpace_of_compactSpace (M.boundary ↘ S)
  apply M.pair.hom.left.isEffectiveCartier_ker_of_atWorstNodalOfRelativeDimensionOne
    (k := k)
  rw [comp_over]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne

/-- The ambient codimension-one point of the numbered component of a Cartier boundary. -/
def boundaryPrime (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    CodimensionOnePoint M.surface := by
  let f := M.pair.hom.left
  let x := M.cycle.componentGenericPoint j
  have hx : coheight x = 0 := by
    dsimp only [x]
    rw [M.cycle.componentGenericPoint_def]
    exact M.boundary.coheight_blowupComponentGeneric (M.cycle.component j)
  have hxi : coheight (f.toImage x) = 0 :=
    (coheight_eq_of_isOpenImmersion f.toImage (x := x)).trans hx
  have hf : f.imageι (f.toImage x) = f x := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
  exact ⟨f x, hf ▸ hM.coheight_subschemeι_of_isMax (coheight_eq_zero.mp hxi)⟩

/-- On underlying points the boundary prime is the image of the component's generic point. -/
@[simp]
theorem coe_boundaryPrime (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    (M.boundaryPrime hM j : M.surface) = M.pair.hom.left (M.cycle.componentGenericPoint j) :=
  (rfl)

/-- Each numbered boundary prime belongs to the set of primes of the boundary ideal. -/
theorem boundaryPrime_mem_boundaryPrimes (hP : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    (M.boundaryPrime hP j : M.surface) ∈ M.boundaryIdeal.boundaryPrimes := by
  refine mem_boundaryPrimes.mpr ⟨?_, (M.boundaryPrime hP j).property⟩
  have hs : (M.boundaryIdeal.support : Set M.surface) = Set.range M.pair.hom.left :=
    M.pair.hom.left.support_ker.trans M.pair.hom.left.isClosedEmbedding.isClosed_range.closure_eq
  rw [M.coe_boundaryPrime]
  rw [← SetLike.mem_coe, hs]
  exact Set.mem_range_self _

/-- The numbering of a marked Cartier boundary as an embedding into its ambient primes. -/
def numberedBoundaryPrimes (hM : M.boundaryIdeal.IsEffectiveCartier) :
    ZMod n ↪ M.boundaryIdeal.boundaryPrimes where
  toFun j := ⟨M.boundaryPrime hM j, M.boundaryPrime_mem_boundaryPrimes hM j⟩
  inj' := by
    intro j l h
    apply M.cycle.componentGenericPoint_injective
    apply M.pair.hom.left.isClosedEmbedding.injective
    simpa only [coe_boundaryPrime] using congrArg Subtype.val h

/-- The prime at a numbered component is the ambient image of its generic point. -/
@[simp]
theorem numberedBoundaryPrimes_apply_val (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    (M.numberedBoundaryPrimes hM j).val = (M.boundaryPrime hM j : M.surface) :=
  (rfl)

/-- Under a pair isomorphism, the ambient prime follows the forward dihedral action. -/
theorem map_boundaryPrime (hM : M.boundaryIdeal.IsEffectiveCartier)
    (hN : N.boundaryIdeal.IsEffectiveCartier) (e : M.pair ≅ N.pair) (j : ZMod n) :
    CodimensionOnePoint.mapOfIsOpenImmersion (surfaceIso e).hom (M.boundaryPrime hM j) =
      N.boundaryPrime hN
        (cycleVertexPerm ((boundaryIso e).boundaryCycleAction M.cycle N.cycle) j) := by
  apply Subtype.ext
  simp only [CodimensionOnePoint.coe_mapOfIsOpenImmersion, coe_boundaryPrime]
  rw [← Scheme.Hom.comp_apply, ← boundaryIso_hom_comp, Scheme.Hom.comp_apply]
  exact congrArg N.pair.hom.left ((boundaryIso e).apply_componentGenericPoint M.cycle N.cycle j)

variable (P : NumberedSurfacePair k n)

/-- The subscheme cut out by the ideal of a numbered boundary is prestable. -/
instance prestable_boundaryImage : PrestableFamily (P.boundaryIdeal.subscheme ↘ Spec (.of k)) := by
  have h : P.boundaryImageIso.hom ≫ (P.boundaryIdeal.subscheme ↘ Spec (.of k)) =
      (P.boundary ↘ Spec (.of k)) := HomIsOver.comp_over
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
    P.boundaryImageIso.hom _).mp (h.symm ▸ P.prestable)

/-- The cycle numbering transported to the subscheme cut out by the boundary ideal. -/
def imageCycle :
    NodalCycleNumbering (Empty.elim : Empty → (P.boundaryIdeal.subscheme ↘ S).smoothLocus) n :=
  P.boundaryImageIso.mapNodalCycleNumbering P.cycle

/-- Transport to the boundary subscheme preserves the numbered branches. -/
theorem boundaryCycleAction_boundaryImageIso :
    P.boundaryImageIso.boundaryCycleAction P.cycle (imageCycle P) = 1 := by
  refine (P.boundaryImageIso.existsUnique_boundaryCycleAction P.cycle
    (D := imageCycle P)).unique (Iso.branch_boundaryCycleAction _ _ _) ?_
  intro j l
  simpa only [map_one, Equiv.Perm.one_apply, imageCycle] using
    (P.boundaryImageIso.branch_mapNodalCycleNumbering P.cycle j l)

/-- The transported component has the same generic point in the ambient surface. -/
theorem imageCycle_genericPoint (j : ZMod n) :
    P.boundaryIdeal.subschemeι ((imageCycle P).componentGenericPoint j) =
      P.pair.hom.left (P.cycle.componentGenericPoint j) := by
  have h := P.boundaryImageIso.apply_componentGenericPoint P.cycle (imageCycle P) j
  rw [boundaryCycleAction_boundaryImageIso, map_one, Equiv.Perm.one_apply] at h
  rw [← h, ← Scheme.Hom.comp_apply, boundaryImageIso_hom_comp]

/-- The two numberings of the ambient boundary primes agree after identifying the
numbered boundary with its image subscheme. -/
theorem boundaryPrimeEmbedding_imageCycle (hD : P.boundaryIdeal.IsEffectiveCartier)
    (j : ZMod n) :
    P.boundaryIdeal.boundaryPrimeEmbedding (P.imageCycle.boundaryPrimeEquiv hD j)
      = P.boundaryPrime hD j := by
  apply Subtype.ext
  rw [coe_boundaryPrimeEmbedding, NodalCycleNumbering.boundaryPrimeEquiv_apply_val,
    P.imageCycle_genericPoint, P.coe_boundaryPrime]

/-- Every ambient boundary prime is the generic point of a numbered component. -/
theorem numberedBoundaryPrimes_surjective (hP : P.boundaryIdeal.IsEffectiveCartier) :
    Function.Surjective (P.numberedBoundaryPrimes hP) := by
  intro x
  let p := P.boundaryIdeal.boundaryPrimeEmbedding x
  have hp : (p : P.surface) ∈ P.boundaryIdeal.support := by
    simpa only [p, coe_boundaryPrimeEmbedding] using (mem_boundaryPrimes.mp x.property).1
  obtain ⟨v, hv⟩ := hP.exists_subschemeι_blowupComponentGeneric_eq (k := k) hp
  obtain ⟨j, hj⟩ := P.imageCycle.component.surjective v
  refine ⟨j, Subtype.ext ?_⟩
  rw [← hj, ← NodalCycleNumbering.componentGenericPoint_def, P.imageCycle_genericPoint] at hv
  simpa only [numberedBoundaryPrimes_apply_val, coe_boundaryPrime, p, coe_boundaryPrimeEmbedding]
    using hv

/-- The numbering enumerates exactly the prime divisors supported on the boundary. -/
theorem mem_range_boundaryPrime_iff (P : NumberedSurfacePair k n)
    (hD : P.boundaryIdeal.IsEffectiveCartier) (x : CodimensionOnePoint P.surface) :
    x ∈ Set.range (P.boundaryPrime hD) ↔ (x : P.surface) ∈ P.boundaryIdeal.support := by
  have hcomp : P.boundaryPrime hD
      = P.boundaryIdeal.boundaryPrimeEmbedding ∘ P.numberedBoundaryPrimes hD := by
    funext j
    exact Subtype.ext (by
      simp only [Function.comp_apply, coe_boundaryPrimeEmbedding, numberedBoundaryPrimes_apply_val])
  rw [hcomp, (P.numberedBoundaryPrimes_surjective hD).range_comp, range_boundaryPrimeEmbedding]
  exact Iff.rfl

variable {P} {Q : NumberedSurfacePair k n}

/-- Transport to the image subschemes preserves the entire action on the numbered branches. -/
theorem imagePairIso_boundaryAction (e : P.pair ≅ Q.pair) :
    (imagePairIso e).boundaryCycleAction P.imageCycle Q.imageCycle =
      (boundaryIso e).boundaryCycleAction P.cycle Q.cycle := by
  let : P.boundaryImageIso.symm.hom.IsOver S :=
    inferInstanceAs (P.boundaryImageIso.inv.IsOver S)
  let : (boundaryIso e ≪≫ Q.boundaryImageIso).hom.IsOver S :=
    inferInstanceAs (((boundaryIso e).hom ≫ Q.boundaryImageIso.hom).IsOver S)
  calc
    _ = (boundaryIso e ≪≫ Q.boundaryImageIso).boundaryCycleAction P.cycle Q.imageCycle *
          P.boundaryImageIso.symm.boundaryCycleAction P.imageCycle P.cycle :=
      Iso.boundaryCycleAction_trans _ _ _ _ _
    _ = _ := by
      have hinv := P.boundaryImageIso.boundaryCycleAction_symm P.cycle P.imageCycle
      rw [boundaryCycleAction_boundaryImageIso, inv_one] at hinv
      rw [Iso.boundaryCycleAction_trans (boundaryIso e) P.cycle Q.cycle, hinv,
        boundaryCycleAction_boundaryImageIso, one_mul, mul_one]

variable {M}

/-- Picard pullback along an isomorphism of numbered pairs takes the line-bundle
class of the total target boundary to that of the total source boundary. -/
theorem pullback_boundaryLineBundleClass (e : M.pair ≅ N.pair) :
    LineBundleClass.pullback (surfaceIso e).hom classOf(N.isEffectiveCartier_boundaryIdeal) =
      classOf(M.isEffectiveCartier_boundaryIdeal) := by
  let hN := N.isEffectiveCartier_boundaryIdeal
  let hc := hN.comap (surfaceIso e).hom
  rw [LineBundleClass.pullback_inv, hN.pullback_mk_toInvertibleSheaf hc,
    LineBundleClass.mk_toInvertibleSheaf_congr hc M.isEffectiveCartier_boundaryIdeal
      (comap_boundaryIdeal_surfaceIso e)]

/-- A numbered pair isomorphism transports a Cartier boundary with nef class of
self-intersection zero to a boundary with the same properties. -/
theorem exists_nef_square_zero_boundary_of_pairIso
    (f : M.pair ≅ N.pair) (h : M.boundaryIdeal.IsEffectiveCartier)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) classOf(h))
    (hsq : Chow.classIntersectionNumber k M.surface classOf(h) classOf(h) = 0) :
    ∃ h' : N.boundaryIdeal.IsEffectiveCartier, LineBundleClass.IsNef k (N.surface ↘ S) classOf(h') ∧
      Chow.classIntersectionNumber k N.surface classOf(h') classOf(h') = 0 := by
  let e := surfaceIso f.symm
  let : e.hom.IsOver S := inferInstanceAs ((surfaceIso f.symm).hom.IsOver S)
  let h' := N.isEffectiveCartier_boundaryIdeal
  have hclass : LineBundleClass.pullback e.hom classOf(h) = classOf(h') :=
    pullback_boundaryLineBundleClass f.symm
  let : Smooth (M.surface ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  refine ⟨h', ?_, ?_⟩
  · rw [← hclass]
    simpa only [comp_over] using hnef.pullback e.hom
  · rw [← hclass, Chow.classIntersectionNumber_pullback_of_isIso, hsq]

end NumberedSurfacePair

variable {L₀ : Type u} [AddCommGroup L₀] {B₀ : LinearMap.BilinForm ℤ L₀}

namespace MarkedPair

variable (M : MarkedPair k n B₀)

/-- The class of the numbered prime divisor in the fixed Picard marking. -/
def boundaryClass (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) : L₀ :=
  M.picardMarking.symm (Additive.ofMul (LineBundleClass.primeDivisorClass (M.boundaryPrime hM j)))

/-- The Picard marking sends the numbered boundary class to the class of its prime divisor. -/
@[simp]
theorem picardMarking_boundaryClass (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    M.picardMarking (M.boundaryClass hM j) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (M.boundaryPrime hM j)) := by
  simp [boundaryClass]

variable {P : MarkedPair k n B₀}

/-- In the Picard marking the sum of the numbered boundary classes is the
class of the reduced Cartier boundary. -/
theorem picardMarking_sum_boundaryClass (P : MarkedPair k n B₀)
    (hD : P.boundaryIdeal.IsEffectiveCartier) :
    P.picardMarking (∑ j, P.boundaryClass hD j) = Additive.ofMul classOf(hD) := by
  let : IsReduced P.boundaryIdeal.subscheme :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := P.boundaryIdeal.subscheme ↘ S)).isReduced
  let p := (P.numberedBoundaryPrimes hD).trans P.boundaryIdeal.boundaryPrimeEmbedding
  have hp (j : ZMod n) : p j = P.boundaryPrime hD j := Subtype.ext (by simp [p])
  rw [map_sum]
  simpa only [P.picardMarking_boundaryClass hD, hp] using
    (hD.ofMul_inv_toInvertibleSheaf_eq_sum_primeDivisorClass p (fun x ↦ by
      rw [funext hp]
      exact (P.mem_range_boundaryPrime_iff hD x).symm)).symm

/-- The marked classes distinguish the components of a nef square-zero boundary. -/
theorem boundaryClass_injective_of_nef_square_zero (M : MarkedPair k n B₀)
    (hD : M.boundaryIdeal.IsEffectiveCartier)
    (hnef : LineBundleClass.IsNef k (M.surface ↘ S) classOf(hD))
    (hsq : Chow.classIntersectionNumber k M.surface classOf(hD) classOf(hD) = 0) :
    Function.Injective (M.boundaryClass hD) := by
  let : ConnectedSpace M.boundaryIdeal.subscheme :=
    GeometricallyConnected.connectedSpace_of_subsingleton (M.boundaryIdeal.subscheme ↘ S)
  have hconn : _root_.IsPreconnected (M.boundaryIdeal.support : Set M.surface) := by
    rw [← range_subschemeι]
    exact isPreconnected_range M.boundaryIdeal.subschemeι.continuous
  intro i j hij
  have hclass := congrArg M.picardMarking hij
  rw [M.picardMarking_boundaryClass, M.picardMarking_boundaryClass] at hclass
  have hp := hD.primeDivisorClass_injOn_of_isPreconnected_of_isNef hconn hnef hsq
    ((M.mem_range_boundaryPrime_iff hD _).mp (Set.mem_range_self i))
    ((M.mem_range_boundaryPrime_iff hD _).mp (Set.mem_range_self j))
    (congrArg Additive.toMul hclass)
  apply (M.numberedBoundaryPrimes hD).injective
  apply Subtype.ext
  rw [M.numberedBoundaryPrimes_apply_val, M.numberedBoundaryPrimes_apply_val, hp]

/-- Equal numbered classes in a common Picard marking transport primitivity,
nefness and square zero of the total reduced boundary class. -/
theorem primitive_nef_square_zero_iff_of_boundaryClass_eq
    (M : MarkedPair k n B₀) (N : MarkedPair k n B₀)
    (hD : M.boundaryIdeal.IsEffectiveCartier) (hE : N.boundaryIdeal.IsEffectiveCartier)
    (hclass : ∀ j, M.boundaryClass hD j = N.boundaryClass hE j) :
    (TauCeti.IsPrimitive (Additive.ofMul classOf(hD)) ∧
      LineBundleClass.IsNef k (M.surface ↘ S) classOf(hD) ∧
      Chow.classIntersectionNumber k M.surface classOf(hD) classOf(hD) = 0) ↔
    (TauCeti.IsPrimitive (Additive.ofMul classOf(hE)) ∧
      LineBundleClass.IsNef k (N.surface ↘ S) classOf(hE) ∧
      Chow.classIntersectionNumber k N.surface classOf(hE) classOf(hE) = 0) := by
  let : IsReduced M.boundaryIdeal.subscheme :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := M.boundaryIdeal.subscheme ↘ S)).isReduced
  let : IsReduced N.boundaryIdeal.subscheme :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := N.boundaryIdeal.subscheme ↘ S)).isReduced
  let p := (M.numberedBoundaryPrimes hD).trans M.boundaryIdeal.boundaryPrimeEmbedding
  let q := (N.numberedBoundaryPrimes hE).trans N.boundaryIdeal.boundaryPrimeEmbedding
  have hp (j : ZMod n) : p j = M.boundaryPrime hD j := Subtype.ext (by simp [p])
  have hq (j : ZMod n) : q j = N.boundaryPrime hE j := Subtype.ext (by simp [q])
  let g : (Chow.intersectionBilinForm k M.surface).IsometryEquiv
      (Chow.intersectionBilinForm k N.surface) := M.marking.symm.trans N.marking
  have hdimM := topologicalKrullDim_eq_of_smoothOfRelativeDimension (M.surface ↘ S) (n := 2)
  have hdimN := topologicalKrullDim_eq_of_smoothOfRelativeDimension (N.surface ↘ S) (n := 2)
  let g' : (Chow.classIntersectionForm k hdimM.le).IsometryEquiv
      (Chow.classIntersectionForm k hdimN.le) :=
    { g.toLinearEquiv with
      map_app' := fun x y ↦ by
        simpa only [Chow.classIntersectionForm_apply, Chow.intersectionBilinForm_apply,
          LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv] using g.map_app y x }
  refine hD.primitive_nef_square_zero_iff_of_picardIsometry hE hdimM hdimN g' p q ?_ ?_ ?_
  · intro x
    rw [funext hp]
    exact (M.mem_range_boundaryPrime_iff hD x).symm
  · intro y
    rw [funext hq]
    exact (N.mem_range_boundaryPrime_iff hE y).symm
  · intro j
    rw [hp, hq, ← M.picardMarking_boundaryClass, ← N.picardMarking_boundaryClass, ← hclass]
    have hg' (a : Additive (LineBundleClass M.surface)) : g' a = g a := rfl
    simp only [hg', g, MarkedPair.picardMarking_apply,
      LinearMap.BilinForm.IsometryEquiv.trans_apply,
      LinearMap.BilinForm.IsometryEquiv.symm_apply_apply]

/-- The Picard marking identifies the orthogonal to the numbered boundary classes with
the geometric boundary orthogonal. -/
theorem picardMarking_mem_boundaryOrthogonal_iff (P : MarkedPair k n B₀)
    (hD : P.boundaryIdeal.IsEffectiveCartier) (x : L₀) :
    P.picardMarking x ∈ P.boundaryIdeal.boundaryOrthogonal k ↔
      x ∈ B₀.orthogonal (Submodule.span ℤ (Set.range (P.boundaryClass hD))) := by
  let U : P.surface.Opens := P.boundaryIdeal.support.compl
  have hU (p : CodimensionOnePoint P.surface) :
      (p : P.surface) ∉ U ↔ p ∈ Set.range (P.boundaryPrime hD) :=
    not_not.trans (P.mem_range_boundaryPrime_iff hD p).symm
  rw [IdealSheafData.boundaryOrthogonal_def P.boundaryIdeal k]
  rw [U.primeDivisorSpanCompl_eq_span_of_mem_iff _ hU]
  simp only [LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    Set.forall_mem_range, ← P.picardMarking_boundaryClass hD, P.intersectionBilinForm_picardMarking]

/-- The Picard marking restricts to the orthogonal of the numbered boundary classes. -/
def boundaryOrthogonalMarking (hD : P.boundaryIdeal.IsEffectiveCartier) :
    B₀.orthogonal (Submodule.span ℤ (Set.range (P.boundaryClass hD))) ≃ₗ[ℤ]
      P.boundaryIdeal.boundaryOrthogonal k := by
  exact P.picardMarking.ofSubmodules _ _
    (Submodule.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := P.picardMarking.surjective x
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
        P.picardMarking_mem_boundaryOrthogonal_iff hD])

/-- The restricted marking acts by the Picard marking on the underlying classes. -/
@[simp]
theorem coe_boundaryOrthogonalMarking_apply (hD : P.boundaryIdeal.IsEffectiveCartier)
    (x : B₀.orthogonal (Submodule.span ℤ (Set.range (P.boundaryClass hD)))) :
    (P.boundaryOrthogonalMarking hD x).val = P.picardMarking x.val :=
  LinearEquiv.ofSubmodules_apply _ _ x

end MarkedPair

variable {L₁ : Type u} [AddCommGroup L₁] {B₁ : LinearMap.BilinForm ℤ L₁}
  {X₀ X₁ : Scheme.{u}} {M : MarkedSurface k n B₀ X₀} {N : MarkedSurface k n B₁ X₁}

namespace FiberRealization

variable [IsIntegral X₀] [X₀.IsSeparated] [X₁.IsSeparated]
  {F : X₀ ⤏ X₁} {I : B₁.IsometryEquiv B₀} {g : DihedralGroup n}

/-- Picard pullback along a fiber realization sends a numbered boundary class to the
class at the inverse image of its component under the forward dihedral action. -/
theorem picard_boundaryClass (R : FiberRealization M N F I g)
    (hM : M.boundaryIdeal.IsEffectiveCartier) (hN : N.boundaryIdeal.IsEffectiveCartier)
    (j : ZMod n) :
    I (N.boundaryClass hN j) = M.boundaryClass hM (cycleVertexPerm g⁻¹ j) := by
  have hprime := M.map_boundaryPrime hM hN R.iso (cycleVertexPerm g⁻¹ j)
  rw [R.boundaryAction_eq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Equiv.Perm.one_apply] at hprime
  apply M.picardMarking.injective
  rw [R.picard_eq, N.picardMarking_boundaryClass, M.picardMarking_boundaryClass, toMul_ofMul]
  exact congrArg Additive.ofMul (hprime ▸
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
      (SurfacePair.surfaceIso R.iso).hom (M.boundaryPrime hM (cycleVertexPerm g⁻¹ j)))

end FiberRealization

namespace GeometricRealization

variable [IsIntegral X₀] [X₀.IsSeparated] [X₁.IsSeparated]
  {T₀ T₁ : Over (Spec (CommRingCat.of k))}
  [Nonempty T₀.left] [Smooth T₀.hom]
  {P₀ : Point T₀ → MarkedSurface k n B₀ X₀} {P₁ : Point T₁ → MarkedSurface k n B₁ X₁}
  {C : T₀.left.PartialMap T₁.left} [IsDominant C.hom] [C.IsOver T₀.hom T₁.hom]
  {F : X₀ ⤏ X₁} [F.IsDominant] (R : GeometricRealization P₀ P₁ C F)

/-- The constant Picard pullback takes the target boundary classes to the source classes
indexed by the inverse dihedral action. The classes can be read at any center in the domain. -/
theorem picard_boundaryClass (c : CenterPoint C)
    (h₀ : (P₀ (c ≫ C.domainSource)).pair.hom.left.ker.IsEffectiveCartier)
    (h₁ : (P₁ (c ≫ C.domainTarget)).pair.hom.left.ker.IsEffectiveCartier)
    (j : ZMod n) :
    R.picard ((P₁ (c ≫ C.domainTarget)).boundaryClass h₁ j) =
      (P₀ (c ≫ C.domainSource)).boundaryClass h₀ (cycleVertexPerm R.boundaryAction⁻¹ j) :=
  (R.fiber c).picard_boundaryClass h₀ h₁ j

section BoundaryOrthogonal

variable {d₀ : ZMod n → L₀} {d₁ : ZMod n → L₁}
  {h₀ : ∀ c, (P₀ c).pair.hom.left.ker.IsEffectiveCartier}
  {h₁ : ∀ c, (P₁ c).pair.hom.left.ker.IsEffectiveCartier}
  (hd₀ : ∀ c j, (P₀ c).boundaryClass (h₀ c) j = d₀ j)
  (hd₁ : ∀ c j, (P₁ c).boundaryClass (h₁ c) j = d₁ j)

local notation "K₀" => B₀.orthogonal (Submodule.span ℤ (Set.range d₀))
local notation "K₁" => B₁.orthogonal (Submodule.span ℤ (Set.range d₁))

/-- Marked Picard pullback restricts to an equivalence between the target and source
boundary orthogonals. -/
def boundaryOrthogonalEquiv : K₁ ≃ₗ[ℤ] K₀ := by
  have hspan : (Submodule.span ℤ (Set.range d₁)).map R.picard.toLinearEquiv.toLinearMap =
      Submodule.span ℤ (Set.range d₀) := by
    obtain ⟨c⟩ := nonempty_centerPoint C
    have h (j : ZMod n) : R.picard (d₁ j) = d₀ (cycleVertexPerm R.boundaryAction⁻¹ j) := by
      simpa only [hd₀, hd₁] using R.picard_boundaryClass c (h₀ _) (h₁ _) j
    simp only [Submodule.map_span, LinearEquiv.coe_toLinearMap,
      LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, ← Set.range_comp', funext h]
    exact congrArg (Submodule.span ℤ) (EquivLike.range_comp d₀ (cycleVertexPerm R.boundaryAction⁻¹))
  exact R.picard.toLinearEquiv.ofSubmodules K₁ K₀
    ((R.picard.map_orthogonal _).trans (congrArg B₀.orthogonal hspan))

/-- The restricted Picard pullback has the same ambient action. -/
@[simp]
theorem coe_boundaryOrthogonalEquiv_apply (x : K₁) :
    (R.boundaryOrthogonalEquiv hd₀ hd₁ x : L₀) = R.picard x := by
  simp [boundaryOrthogonalEquiv]

end BoundaryOrthogonal

variable {P : Point T₀ → MarkedSurface k n B₀ X₀}
  {C₀ : T₀.left.PartialMap T₀.left} [IsDominant C₀.hom] [C₀.IsOver T₀.hom T₀.hom]
  {F₀ : X₀ ⤏ X₀} [F₀.IsDominant] (A : GeometricRealization P P C₀ F₀)
  (D : ZMod n → L₀) (hD : ∀ c, (P c).pair.hom.left.ker.IsEffectiveCartier)
  (hmark : ∀ c j, (P c).boundaryClass (hD c) j = D j)

include hmark in
/-- Pullback in the common marking subtracts the forward boundary shift before
applying the branch sign to the index. -/
theorem picard_apply_boundaryClass (j : ZMod n) :
    A.picard (D j) = D (A.orientation • (j - A.boundaryPerm 0)) := by
  obtain ⟨c⟩ := nonempty_centerPoint C₀
  have h := A.picard_boundaryClass c (hD _) (hD _) j
  rwa [hmark, hmark, cycleVertexPerm_inv_apply, ← A.orientation_def, ← A.boundaryPerm_def] at h

include hmark in
/-- For a fixed marked boundary, the Picard pullback together with the branch orientation
of a geometric self-realization belongs to the signed boundary isometry group. -/
theorem picard_mem_signedBoundaryIsometryGroup :
    (B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation) ∈
      signedBoundaryIsometryGroup B₀ D := by
  refine (mem_signedBoundaryIsometryGroup_iff B₀ D).2
    ⟨-(A.orientation • A.boundaryPerm 0), fun j ↦ ?_⟩
  simpa only [LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm, sub_eq_add_neg,
    smul_add, smul_neg] using A.picard_apply_boundaryClass D hD hmark j

include hmark in
/-- An orientation-preserving geometric self-realization of a fixed marked boundary
acts by a boundary rotation on the Picard lattice. -/
theorem picard_mem_boundaryRotationGroup (hpos : A.orientation = 1) :
    B₀.isometryGroupEquivIsometryEquiv.symm A.picard ∈ boundaryRotationGroup B₀ D := by
  have h := A.picard_mem_signedBoundaryIsometryGroup D hD hmark
  rw [hpos] at h
  simpa only [mem_boundaryRotationGroup_iff, mem_signedBoundaryIsometryGroup_iff, one_smul] using h

include hmark in
/-- The signed Picard action of a geometric self-realization in a fixed boundary marking. -/
def toSignedBoundaryIsometry : signedBoundaryIsometryGroup B₀ D :=
  ⟨(B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation),
    A.picard_mem_signedBoundaryIsometryGroup D hD hmark⟩

@[simp]
theorem coe_toSignedBoundaryIsometry :
    (↑(A.toSignedBoundaryIsometry D hD hmark) : B₀.isometryGroup × ℤˣ) =
      (B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation) :=
  (rfl)

include hmark in
@[simp]
theorem toSignedBoundaryIsometry_refl :
    (GeometricRealization.refl P).toSignedBoundaryIsometry D hD hmark = 1 := by
  apply Subtype.ext
  rw [coe_toSignedBoundaryIsometry, Subgroup.coe_one]
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    refine LinearEquiv.ext fun a ↦ ?_
    simp only [refl_picard, LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm]
    rfl
  · simp [orientation_def]

variable [PreirreducibleSpace T₀.left]
  {C₁ : T₀.left.PartialMap T₀.left} [IsDominant C₁.hom] [C₁.IsOver T₀.hom T₀.hom]
  {F₁ : X₀ ⤏ X₀} [F₁.IsDominant]

include hmark in
/-- Signed Picard actions compose by pullback, with the first geometric map's action
on the left of the product. -/
@[simp]
theorem toSignedBoundaryIsometry_comp (A' : GeometricRealization P P C₁ F₁) :
    (A.comp A').toSignedBoundaryIsometry D hD hmark =
      A.toSignedBoundaryIsometry D hD hmark * A'.toSignedBoundaryIsometry D hD hmark := by
  apply Subtype.ext
  simp only [coe_toSignedBoundaryIsometry, Subgroup.coe_mul, Prod.mk_mul_mk]
  refine Prod.ext ?_ ((A.comp_orientation A').trans (mul_comm _ _))
  apply Subtype.ext
  refine LinearEquiv.ext fun a ↦ ?_
  simp only [comp_picard, Subgroup.coe_mul, mul_apply_eq_comp,
    LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm]
  rfl

end GeometricRealization

end QPainleve.SignedClusterModularGroup

namespace QPainleve.SignedClusterModularGroup.ContractedToricFiber

open Multiplicative QPainleve.CharacterTorus TauCeti TauCeti.Toric LineBundleClass

variable {k : Type} [Field k] [IsAlgClosed k]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]
  {r m n : ℕ} [NeZero m] [NeZero n] {L : Type} [AddCommGroup L]
  {B : LinearMap.BilinForm ℤ L} {b : Module.Basis (Fin 2) ℤ N}
  {s : Fin r → Φ.Ray} {hΦ : Φ.IsRegular}

variable [PrestableFamily ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k))] {γ : Type*}
  {a : γ → ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k)).smoothLocus}
  {T : NodalCycleNumbering a m} {origin : ZMod m}
  {ι : L →ₗ[ℤ] (Additive (LineBundleClass (Φ.finiteFanScheme k)) × (Fin r → ℤ))}
  {c : Multiplicative (Fin r → ℤ) →* kˣ} {M : MarkedSurface k n B (scheme k (Fin r →₀ ℤ))}
  (p : ContractedToricFiber b s hΦ T origin ι c M)

local notation "center" => (fun j : Fin r ↦ c (ofAdd (Pi.single j 1)))

/-- The Weil multiplicity of the total transform of the boundary along a strict toric ray. -/
def totalBoundaryRayMultiplicity (hD : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) : ℤ :=
  letI := Fan.isIntegral_internalBlowupTower k b s center hΦ
  letI := M.integral
  Fan.internalBlowupRayMultiplicity k hΦ b s center (hD.comap_of_isDominant p.projection) ρ

/-- The contracted boundary multiplicity is the ray coefficient of the pulled-back divisor. -/
theorem totalBoundaryRayMultiplicity_def (hD : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) :
    letI := Fan.isIntegral_internalBlowupTower k b s center hΦ
    letI := M.integral
    p.totalBoundaryRayMultiplicity hD ρ =
      Fan.internalBlowupRayMultiplicity k hΦ b s center (hD.comap_of_isDominant p.projection) ρ :=
  (rfl)

/-- Every ray of the strict toric boundary occurs in the total transform. -/
theorem totalBoundaryRayMultiplicity_pos (hD : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) :
    0 < p.totalBoundaryRayMultiplicity hD ρ := by
  rw [p.totalBoundaryRayMultiplicity_def, Fan.internalBlowupRayMultiplicity_pos_iff,
    p.support_comap]
  exact (mem_boundaryPrimes.mp
    (Fan.internalBlowupBoundaryPrimeEquiv k hΦ b s center ρ).property).1

/-- The marked inclusion sends the total boundary class to the weighted strict boundary
class with its actual pullback multiplicities. -/
theorem inclusion_sum_boundaryClass (hD : M.boundaryIdeal.IsEffectiveCartier) :
    ι (∑ j, M.boundaryClass hD j) =
      Fan.markedBoundaryMap k hΦ s (p.totalBoundaryRayMultiplicity hD) := by
  let := Fan.isIntegral_internalBlowupTower k b s center hΦ
  let := M.integral
  have hPullback := hD.comap_of_isDominant p.projection
  have hclass : pullback p.projection (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ =
      (LineBundleClass.mk hPullback.toInvertibleSheaf)⁻¹ := by
    rw [pullback_inv, hD.pullback_mk_toInvertibleSheaf hPullback]
  rw [← p.marked_pullback, M.picardMarking_sum_boundaryClass, toMul_ofMul, hclass]
  exact Fan.internalBlowupPicardMarking_symm_ofMul_inv_toInvertibleSheaf
    k hΦ b s center hPullback p.support_comap.le

end QPainleve.SignedClusterModularGroup.ContractedToricFiber
