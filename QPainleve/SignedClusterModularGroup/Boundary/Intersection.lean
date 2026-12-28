/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import QPainleve.AlgebraicGeometry.Chow.NodalIntersection
public import QPainleve.AlgebraicGeometry.Chow.Nef.Basic
public import QPainleve.AlgebraicGeometry.SurfacePair.Classes
import QPainleve.AlgebraicGeometry.Curves.DualGraph.Cycle.Basic
import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk

/-!
# Intersection form of a nef square-zero boundary cycle

An ordered cycle of the components of a nodal Cartier divisor has its off-diagonal
intersections given by the nodes between those components. When the total divisor is
nef of square zero, its intersection with each component vanishes. The resulting
Picard Gram matrix is the negative cycle Laplacian, including the single-component
and two-component cycles.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData LinearMap

universe u

namespace QPainleve.BoundaryCycle

variable {n : ℕ}

variable [NeZero n] {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "B" => Chow.intersectionBilinForm k X
local notation "D(" p ")" => Additive.ofMul (LineBundleClass.primeDivisorClass p)
local notation "cl" => Scheme.CartierDivisor.weilToLineBundleClassHom X

/-- In a nef, square-zero nodal Cartier divisor with cyclically labelled components
and nodes, the Picard intersection form on the component classes is the negative
cycle Laplacian. For distinct components, the incidence condition specifies the
actual points common to their supports. The two cyclic incidences are counted
separately, so the formula also holds for one component or two components. -/
theorem intersectionBilinForm_eq_of_nodal_cycle {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (hnodal : AtWorstNodalOfRelativeDimensionOne (I.subscheme ↘ Spec (.of k)))
    (hnef : ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹).IsNef k (X ↘ Spec (.of k)))
    (hsq : Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 0)
    (p : ZMod n ↪ CodimensionOnePoint X) (node : ZMod n ↪ X)
    (hp : ∀ q : CodimensionOnePoint X, (q : X) ∈ I.support ↔ q ∈ Set.range p)
    (hinc : ∀ i j, i ≠ j →
      closure {(p i : X)} ∩ closure {(p j : X)} =
        node '' {e | (e = i ∧ j = i + 1) ∨ (e = j ∧ i = j + 1)}) :
    let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    let : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
      (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    ∀ i j : ZMod n, B (D(p i)) (D(p j)) =
      (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) := by
  intro _ _
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  let : IsReduced I.subscheme := hnodal.isReduced
  let : ∀ q : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (q : X)) :=
    fun q ↦ IsNormalScheme.isDiscreteValuationRing_stalk q.val q.property
  let W := hI.toCartierDivisor.toWeilDivisor
  have hW : 0 ≤ W :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
      hI.isEffective_toCartierDivisor
  have hclass : cl W = Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
    dsimp only [W]
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor,
      hI.toLineBundleClass_toCartierDivisor]
  have hsumClass := hclass.trans (hI.ofMul_inv_toInvertibleSheaf_eq_sum_primeDivisorClass p hp)
  have hmem (i : ZMod n) : p i ∈ W.support := by
    rw [Finsupp.mem_support_iff, ← WeilDivisor.coeff]
    exact fun hz ↦ (hI.coeff_toWeilDivisor_eq_zero_iff (p i)).mp hz ((hp _).mpr
      (Set.mem_range_self i))
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)
  have hzero (i : ZMod n) : B (D(p i)) (∑ j, D(p j)) = 0 := by
    rw [← hsumClass, Chow.intersectionBilinForm_apply, toMul_ofMul,
      Chow.classIntersectionNumber_comm]
    apply (Chow.classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero_iff k hdim hW
      (by simpa only [hclass, toMul_ofMul] using hnef)).mp
      (by simpa only [hclass, toMul_ofMul] using hsq) _ (hmem i)
  have hoff : (B).HasCyclePairings (fun i ↦ D(p i)) := by
    rw [BilinForm.hasCyclePairings_iff]
    intro i j hij
    rw [Chow.intersectionBilinForm_apply, toMul_ofMul, toMul_ofMul,
      Chow.classIntersectionNumber_eq_ncard_of_nodal hI hnodal (p.injective.ne hij)
        ((hp _).mpr (Set.mem_range_self i)) ((hp _).mpr (Set.mem_range_self j)),
      hinc i j hij, Set.ncard_image_of_injective _ node.injective,
      DualGraph.ncard_cycle_edges_of_ne i j hij]
    simp only [Nat.cast_add, apply_ite ((↑) : ℕ → ℤ), Nat.cast_zero, Nat.cast_one,
      eq_sub_iff_add_eq, (eq_comm : j + 1 = i ↔ i = j + 1)]
  intro i j
  have he := congrFun (congrFun (hoff.gram_eq_neg_cyclicLaplacian_iff.mpr hzero) i) j
  rw [Matrix.of_apply, Matrix.neg_apply, cyclicLaplacian_apply] at he
  rw [he]
  simp only [eq_sub_iff_add_eq, (eq_comm : i + 1 = j ↔ j = i + 1),
    (eq_comm : j + 1 = i ↔ i = j + 1)]
  split <;> ring

end QPainleve.BoundaryCycle

open Scheme LineBundleClass

namespace QPainleve.MarkedPair

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n] {L : Type u}
  [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  (M : MarkedPair k n B)

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => (M.surface ↘ S)
local notation "D" => M.boundaryIdeal
local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

/-- The Gram matrix of a marked nef square-zero cycle is the negative cycle Laplacian.
The two nodes of a two-component boundary contribute separately. -/
theorem intersectionForm_boundaryClass (hD : (D).IsEffectiveCartier)
    (hnef : (classOf(hD)).IsNef k f)
    (hsq : Chow.classIntersectionNumber k M.surface classOf(hD) classOf(hD) = 0)
    (i j : ZMod n) :
    B (M.boundaryClass hD i) (M.boundaryClass hD j) =
      (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) := by
  let A := M.imageCycle
  let p := (A.boundaryPrimeEquiv hD).toEmbedding.trans (D).boundaryPrimeEmbedding
  have hp (a : ZMod n) : p a = M.boundaryPrime hD a := M.boundaryPrimeEmbedding_imageCycle hD a
  have hprimes : (p : ZMod n → CodimensionOnePoint M.surface) = M.boundaryPrime hD := funext hp
  have hsupport (q : CodimensionOnePoint M.surface) : (q : M.surface) ∈ (D).support ↔
      q ∈ Set.range p := by
    rw [hprimes]
    exact (M.mem_range_boundaryPrime_iff hD q).symm
  have hinc (a b : ZMod n) (hab : a ≠ b) :
      closure {(p a : M.surface)} ∩ closure {(p b : M.surface)} =
        A.ambientNode '' {e | (e = a ∧ b = a + 1) ∨ (e = b ∧ a = b + 1)} := by
    simpa only [p, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      coe_boundaryPrimeEmbedding] using A.closure_boundaryPrime_inter_of_ne hD hab
  rw [← M.intersectionBilinForm_picardMarking, M.picardMarking_boundaryClass,
    M.picardMarking_boundaryClass, ← hp i, ← hp j]
  exact BoundaryCycle.intersectionBilinForm_eq_of_nodal_cycle hD
    PrestableFamily.atWorstNodalOfRelativeDimensionOne hnef hsq p
    ⟨A.ambientNode, A.ambientNode_injective⟩ hsupport hinc i j

end QPainleve.MarkedPair
