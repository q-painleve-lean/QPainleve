/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Triangular polynomial families in a monogenic algebra

A polynomial of degree at most its column index contributes its coefficient
at that index to the determinant in the power basis. The coefficient may
vanish or be a zero divisor.
-/

public noncomputable section

open Polynomial Module Matrix

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f : R[X]} {n : ℕ} (hf : f.Monic) (h : f.natDegree = n)
    (p : Fin n → R[X]) (hp : ∀ i, (p i).natDegree ≤ i.val)

include hp in
/-- The determinant in the power basis for a family of bounded degrees. -/
theorem det_mk_of_natDegree_le :
    (rootPowBasis hf h).det (fun i ↦ mk f (p i)) =
      ∏ i, (p i).coeff i.val := by
  nontriviality R
  let b := rootPowBasis hf h
  have hb : b = (powerBasisAux' hf).reindex (finCongr h) := by
    ext i
    rw [rootPowBasis_apply, Basis.reindex_apply, powerBasisAux'_apply]
    rfl
  have he : b.toMatrix (fun k ↦ mk f (p k)) = Matrix.of fun (i j : Fin n) ↦ (p j).coeff i := by
    ext i j
    have hj : (p j).natDegree < f.natDegree := by rw [h]; exact (hp j).trans_lt j.isLt
    rw [Basis.toMatrix_apply, hb, Basis.repr_reindex_apply,
      powerBasisAux'_repr_apply_to_fun,
      modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr (degree_lt_degree hj)]
    rfl
  rw [Basis.det_apply, he, det_of_isUpperTriangular (matrixOfPolynomials_isUpperTriangular p hp)]
  rfl

include hf h hp in
/-- Such a family is a basis exactly when each diagonal coefficient is a unit. -/
theorem isBasis_mk_iff_of_natDegree_le :
    LinearIndependent R (fun i ↦ mk f (p i)) ∧
      Submodule.span R (Set.range fun i ↦ mk f (p i)) = ⊤ ↔
        ∀ i, IsUnit ((p i).coeff i.val) := by
  rw [Basis.is_basis_iff_det (rootPowBasis hf h),
    det_mk_of_natDegree_le hf h p hp, IsUnit.prod_iff]
  simp

end AdjoinRoot
