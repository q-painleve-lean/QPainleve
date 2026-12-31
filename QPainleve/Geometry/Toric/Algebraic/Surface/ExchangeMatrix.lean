/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Cluster.ChargeKernel.Coordinates
public import QPainleve.Algebra.Cluster.ChargeKernel.Word
public import QPainleve.Geometry.Toric.Algebraic.Fan.Charge

import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import QPainleve.Algebra.Cluster.ChargeKernel.Basic

/-!
# Exchange matrices of labeled toric rays

An ordered rank-two lattice basis and a finite labeled family of rays determine
the exchange matrix used for cluster words. The same ray charges realize any
skew exchange matrix with these determinant entries.
-/

public noncomputable section

open Module QPainleve.Cluster

namespace TauCeti.Toric.Fan

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Fintype ι] [DecidableEq ι]

/-- The skew exchange matrix of the primitive charges of the labeled rays,
paired by the determinant in the given lattice frame. -/
def rayExchangeMatrix (b : Basis (Fin 2) ℤ N) (s : ι → Φ.Ray) : SkewExchangeMatrix ι :=
  .ofMatrix (chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s))
    (isSkewSymmetrizer_chargeExchangeMatrix _ b.detDualEquiv_self _)

/-- The underlying integer matrix pairs the ray charges in the given frame. -/
@[simp]
theorem rayExchangeMatrix_matrix (b : Basis (Fin 2) ℤ N) (s : ι → Φ.Ray) :
    (rayExchangeMatrix b s).matrix =
      chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s) :=
  SkewExchangeMatrix.matrix_ofMatrix _ _

/-- Coordinate charges that agree with the primitive ray generators in the given basis
give the ray exchange matrix after reindexing to the ray labels. -/
theorem reindex_ofChargeCoordinates_eq_rayExchangeMatrix {κ : Type*}
    (b : Basis (Fin 2) ℤ N) (s : ι → Φ.Ray) (o : ι ≃ κ) {c : κ → Fin 2 → ℤ}
    (h : ∀ j, b.repr (s j).primitiveGenerator = c (o j)) :
    (SkewExchangeMatrix.ofChargeCoordinates c).reindex o.symm = rayExchangeMatrix b s := by
  apply SkewExchangeMatrix.ext
  ext j k
  rw [SkewExchangeMatrix.reindex_matrix, Matrix.submatrix_apply, rayExchangeMatrix_matrix,
    ← SkewExchangeMatrix.ofChargeCoordinates_matrix_eq_chargeExchangeMatrix]
  simp only [Equiv.symm_symm, SkewExchangeMatrix.ofChargeCoordinates_matrix_apply,
    rayChargeMap_single, h]

/-- Realize a skew exchange matrix with the given determinant entries by the labeled ray charges. -/
def rayChargeSeed (b : Basis (Fin 2) ℤ N) (s : ι → Φ.Ray) {E : SkewExchangeMatrix ι}
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s)) :
    ChargeSeed E N :=
  ⟨b.detDualEquiv.toLinearMap, rayChargeMap s, b.detDualEquiv_self, hE.symm⟩

/-- The pairing of a ray charge seed is the determinant in its lattice frame. -/
@[simp]
theorem rayChargeSeed_form (b : Basis (Fin 2) ℤ N) (s : ι → Φ.Ray) {E : SkewExchangeMatrix ι}
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s)) :
    (rayChargeSeed b s hE).form = b.detDualEquiv.toLinearMap :=
  (rfl)

/-- The charge map of a ray charge seed sends basis vectors to the primitive ray generators. -/
@[simp]
theorem rayChargeSeed_charge (b : Basis (Fin 2) ℤ N) (s : ι → Φ.Ray) {E : SkewExchangeMatrix ι}
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s)) :
    (rayChargeSeed b s hE).charge = rayChargeMap s :=
  (rfl)

/-- If the labeled ray charges span a finite-index sublattice of the rank-two lattice,
the determinant exchange matrix has exactly the ray-charge kernel. -/
theorem ker_chargeExchangeMatrix_rayChargeMap
    (b : Module.Basis (Fin 2) ℤ N) (s : ι → Φ.Ray)
    (hindex : (rayChargeMap s).range.toAddSubgroup.index ≠ 0) :
    (chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s)).mulVecLin.ker =
      (rayChargeMap s).ker := by
  let : Module.Free ℤ N := Module.Free.of_basis b
  let : Module.Finite ℤ N := Module.Finite.of_basis b
  let : (rayChargeMap s).range.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr hindex
  refine ker_chargeExchangeMatrix _ _ (fun z hz ↦ ?_) ?_
  · have hz' (t : N) : b.detDualEquiv t z = 0 := hz t
    apply b.detDualEquiv.injective
    rw [map_zero]
    ext t
    simp only [b.detDualEquiv_swap z t, hz' t, neg_zero, LinearMap.zero_apply]
  · exact AddSubgroup.finrank_eq_of_finiteIndex (rayChargeMap s).range.toAddSubgroup

/-- Orientation reversal negates the exchange matrix without changing the ray charges. -/
@[simp]
theorem chargeExchangeMatrix_reindex_swap {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {l : N →+ V} {Φ : Fan l} (b : Module.Basis (Fin 2) ℤ N)
    {ι : Type} [DecidableEq ι] (s : ι → Φ.Ray) [Fintype ι] :
    chargeExchangeMatrix (b.reindex (Equiv.swap 0 1)).detDualEquiv.toLinearMap (rayChargeMap s) =
      -chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s) := by
  ext j k
  simp [chargeExchangeMatrix_apply]

end TauCeti.Toric.Fan
