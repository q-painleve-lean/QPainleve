/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.SignedClusterModularGroup.SarkisovDegree.PositiveSection.Iteration

import QPainleve.SignedClusterModularGroup.SarkisovDegree.PositiveSection.HighFibers
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.CoordinateBoundary

/-!
# Initial marks for positive-section preparation

The source and target logarithmic projections determine the two pole factorizations on
the actual closed-point resolution of the plane map. These factorizations give a full
selection of positive pivots and identify the first centers to keep on the invariant fibers.
The remaining fiber coefficient and the orders of those centers satisfy the inequality
for the decreasing quadric exit in Case C of [Lutz, Proposition 8.11][HKL].

[HKL]: https://arxiv.org/pdf/2005.05010v3#page=73
-/

public section

open AlgebraicGeometry CategoryTheory Module QPainleve TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry LineBundleClass TauCeti.SymmetricAlgebra
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan.LogarithmicProjection

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of k₀)
local notation "plane[" b "," hi "]" => Fan.projectiveSpace b hi
local notation "planeIso[" b "," hi "]" =>
  (Fan.projectivePlaneIso k₀ b hi ≪≫ Basis.polynomialProjIso (Pi.basisFun k₀ (Fin 3)))
local notation "rankTwo[" b "]" => Eq.trans (finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "fiberRay[" r "," t "]" => r ((![1, 3] : Fin 2 → Fin 4) t)
local notation "center[" b "," ρ "," c "]" =>
  Fan.Ray.binomialCenter ρ k₀ rankTwo[b] (Basis.detDualEquiv_self b (Fan.Ray.primitiveGenerator ρ))
    (Fan.Ray.surjective_detCharacter ρ b) c (IsLocalRing.closedPoint k₀)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {X : Scheme} [X.Over (Spec (.of k₀))] [SmoothOfRelativeDimension 2 (X ↘ Spec
    (.of k₀))]
  {D : X.IdealSheafData} {A B : LogarithmicProjection k₀ i D} {n e : ℕ}
  {b' : Basis (Fin 2) ℤ N} {hi : IsIntegralLattice i}

local notation "f" => ((A.fan.finiteFanScheme k₀) ↘ S)

/-- A marked logarithmic Hirzebruch-to-plane resolution whose high centers lie on
invariant fiber orbits has an initial selection filling all positive-section pivot
slots. Its retained centers are first over their base points, lie off the strict
section, and occupy distinct invariant fibers. The selected pivot orders and original
high orders satisfy the strict inequality for the prepared quadric exit. -/
theorem HirzebruchPlaneResolution.exists_positiveSectionMarking
    (M : HirzebruchPlaneResolution A B b' hi e n) :
    let high := Finset.univ.filter (fun j ↦ M.fiberDegree < 2 * M.order j)
    high.Nonempty →
    (∀ j ∈ high, ∃ t : Fin 2, ∃ c : k₀ˣ,
      M.closed.baseCenter j = center[M.basis,fiberRay[M.rays,t],c]) →
    (high.card = 1 ∨ high.card = 2) ∧ (∀ j ∈ high, M.order j ≤ M.fiberDegree) ∧
      ∃ s : PositiveSectionMarking M (↑high : Type), s.index = Subtype.val ∧
        2 * (preparedFiberCoefficient M.positiveCenters M.order e M.fiberCoefficient -
            ∑ j : high, M.order (s.index j)) <
          (2 - (Fintype.card (↑high : Type) : ℤ)) * M.fiberDegree := by
  intro high hhigh hcenters
  let : Nonempty A.fan.cones := A.isComplete.nonempty_cones
  let : SmoothOfRelativeDimension 2 f := M.smooth
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  let : IsNoetherian (A.fan.finiteFanScheme k₀) := M.noetherian
  let : M.top.Over S := ⟨M.tower.toBase ≫ f⟩
  let : SmoothOfRelativeDimension 2 (M.top ↘ S) := M.closed.smoothOfRelativeDimension f
  let : M.tower.toBase.IsOver S := ⟨rfl⟩
  let : M.planeMap.IsOver S := ⟨M.planeMap_over⟩
  let : M.iso.hom.IsOver S := M.iso_isOver
  let := Fan.projectivePlaneIso_trans_polynomialProjIso_hom_isOver k₀ b' hi (Pi.basisFun k₀ (Fin 3))
  let : SmoothOfRelativeDimension 2 ((Fan.finiteFanScheme k₀ (plane[b',hi])) ↘ S) := by
    let := (Fan.isComplete_projectiveSpace b' hi).nonempty_cones
    simpa only [rankTwo[b'], Fan.finiteFanScheme_over k₀] using
      (Fan.isRegular_projectiveSpace b' hi).smoothOfRelativeDimension_finiteFanSchemeToSpec k₀
  let : Smooth (M.top ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  have htarget := B.comap_boundaryIdeal_of_eq_iso_comp rankTwo[M.basis] M.iso
    (Fan.isComplete_projectiveSpace b' hi) (M.planeMap ≫ (planeIso[b',hi]).inv)
    M.target_fan M.target_hom
  rw [ramificationIdealSheaf_comp k₀ M.planeMap (planeIso[b',hi]).inv 2,
    ramificationIdealSheaf_eq_top_of_isOpenImmersion k₀ (planeIso[b',hi]).inv,
    comap_top, mul_top] at htarget
  have hprep := M.closed.exists_positiveSection_preparation_of_high_fiber_centers k₀ M.basis e
    A.isRegular A.isComplete M.rays M.rays_eq b' hi M.planeMap M.planeMap_over
    M.planeMap_birational (D.comap M.iso.inv) M.source_pole htarget
  dsimp only at hprep
  rw [← M.lineClass_def, ← M.fiberDegree_def, ← M.fiberCoefficient_def,
    show Finset.univ.filter (fun j ↦ M.fiberDegree < 2 * -M.lineClass.2 j) = high by
      simp only [high, M.order_def]] at hprep
  simp only [← M.order_def, ← M.sectionCenters_def, ← M.positiveCenters_def] at hprep
  obtain ⟨hsize, -, ⟨fiber, hmarks⟩, hcount, -, -, hbound⟩ := hprep hhigh hcenters
  have hdisj := M.closed.disjoint_sectionCenters_of_fiberCenters k₀ M.basis A.isRegular
    A.isComplete M.rays high hcenters
  rw [← M.sectionCenters_def] at hdisj
  refine ⟨hsize, fun j hj ↦ (hmarks ⟨j, hj⟩).1,
    ⟨hcount, fiber, Subtype.val, fun j ↦ (hmarks j).2.1, ?_,
      fun j hj ↦ Finset.disjoint_left.mp hdisj hj j.property⟩, rfl, ?_⟩
  · intro j
    obtain ⟨c, he⟩ := (hmarks j).2.2
    rw [M.ruling_def]
    apply (A.fan.mem_support_rayBoundaryIdeal_hirzebruch_coordinateFiber_iff k₀ M.basis e
      A.isRegular M.rays M.rays_eq (fiber j) _).mp
    rw [he]
    exact ((fiberRay[M.rays,fiber j]).binomialCenter_apply_mem_support_rayBoundaryIdeal_iff k₀
      rankTwo[M.basis] (M.basis.detDualEquiv_self _)
      ((fiberRay[M.rays,fiber j]).surjective_detCharacter M.basis)
      c (fiberRay[M.rays,fiber j]) (IsLocalRing.closedPoint k₀)).mpr rfl
  · simpa only [Finset.sum_coe_sort, Fintype.card_coe] using
      (hbound M.order (fun _ _ ↦ le_rfl)).1

end TauCeti.Toric.Fan.LogarithmicProjection
