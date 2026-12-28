/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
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
    ((powerBasisAux' hf).reindex (finCongr h)).det (fun i ↦ mk f (p i)) =
      ∏ i, (p i).coeff i.val := by
  nontriviality R
  let b := (powerBasisAux' hf).reindex (finCongr h)
  have he (i j : Fin n) : b.toMatrix (fun k ↦ mk f (p k)) i j = (p j).coeff i.val := by
    have hj : (p j).natDegree < f.natDegree := by rw [h]; exact (hp j).trans_lt j.isLt
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply, powerBasisAux'_repr_apply_to_fun,
      modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr (degree_lt_degree hj)]
    rfl
  have ht : (b.toMatrix (fun k ↦ mk f (p k))).IsUpperTriangular := by
    intro i j hji
    rw [he]
    exact coeff_eq_zero_of_natDegree_lt ((hp j).trans_lt hji)
  rw [Basis.det_apply, det_of_isUpperTriangular ht]
  exact Finset.prod_congr rfl fun i _ ↦ he i i

include hf h hp in
/-- Such a family is a basis exactly when each diagonal coefficient is a unit. -/
theorem isBasis_mk_iff_of_natDegree_le :
    LinearIndependent R (fun i ↦ mk f (p i)) ∧
      Submodule.span R (Set.range fun i ↦ mk f (p i)) = ⊤ ↔
        ∀ i, IsUnit ((p i).coeff i.val) := by
  rw [Basis.is_basis_iff_det ((powerBasisAux' hf).reindex (finCongr h)),
    det_mk_of_natDegree_le hf h p hp, IsUnit.prod_iff]
  simp

end AdjoinRoot
