/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Support
public import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
public import QPainleve.SignedClusterModularGroup.Realization.Surface
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Chow.Nef.Boundary
import QPainleve.AlgebraicGeometry.Curves.Node.BoundaryRestriction
import QPainleve.AlgebraicGeometry.Curves.Node.Cartier
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
import QPainleve.LinearAlgebra.BilinearForm.Isometry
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

universe u

namespace QPainleve.SignedClusterModularGroup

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

end SurfacePair

variable [IsSepClosed k] {n : ℕ} [NeZero n]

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

/-- The numbering of a Cartier boundary as an embedding into its ambient primes. -/
def numberedBoundaryPrimes (hM : M.boundaryIdeal.IsEffectiveCartier) :
    ZMod n ↪ M.boundaryIdeal.boundaryPrimes :=
  (M.imageCycle.boundaryPrimeEquiv hM).toEmbedding

/-- The ambient codimension-one point of the numbered component of a Cartier boundary. -/
def boundaryPrime (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    CodimensionOnePoint M.surface :=
  M.boundaryIdeal.boundaryPrimeEmbedding (M.numberedBoundaryPrimes hM j)

/-- On underlying points the boundary prime is the image of the component's generic point. -/
@[simp]
theorem coe_boundaryPrime (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    (M.boundaryPrime hM j : M.surface) = M.pair.hom.left (M.cycle.componentGenericPoint j) := by
  rw [boundaryPrime, coe_boundaryPrimeEmbedding, numberedBoundaryPrimes, Equiv.toEmbedding_apply,
    NodalCycleNumbering.boundaryPrimeEquiv_apply_val, M.imageCycle_genericPoint]

/-- Each numbered boundary prime belongs to the set of primes of the boundary ideal. -/
theorem boundaryPrime_mem_boundaryPrimes (hP : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    (M.boundaryPrime hP j : M.surface) ∈ M.boundaryIdeal.boundaryPrimes := by
  rw [boundaryPrime, coe_boundaryPrimeEmbedding]
  exact (M.numberedBoundaryPrimes hP j).property

/-- The prime at a numbered component is the ambient image of its generic point. -/
@[simp]
theorem numberedBoundaryPrimes_apply_val (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    (M.numberedBoundaryPrimes hM j).val = (M.boundaryPrime hM j : M.surface) := by
  rw [boundaryPrime, coe_boundaryPrimeEmbedding]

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

/-- The two numberings of the ambient boundary primes agree after identifying the
numbered boundary with its image subscheme. -/
@[simp]
theorem boundaryPrimeEmbedding_imageCycle (hD : P.boundaryIdeal.IsEffectiveCartier)
    (j : ZMod n) :
    P.boundaryIdeal.boundaryPrimeEmbedding (P.imageCycle.boundaryPrimeEquiv hD j)
      = P.boundaryPrime hD j :=
  (rfl)

/-- Every ambient boundary prime is the generic point of a numbered component. -/
theorem numberedBoundaryPrimes_surjective (hP : P.boundaryIdeal.IsEffectiveCartier) :
    Function.Surjective (P.numberedBoundaryPrimes hP) :=
  (P.imageCycle.boundaryPrimeEquiv hP).surjective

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
@[simp]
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

end QPainleve.SignedClusterModularGroup
