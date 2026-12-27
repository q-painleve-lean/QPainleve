/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Matrix

/-!
# Laurent matrix windows
-/

public noncomputable section

open scoped LaurentSeries
open Matrix Submodule

namespace TauCeti.LaurentSeries

variable {m n l : Type*} {a b : ℤ}

/-- A matrix jet has one coordinate for each entry and each degree in [a, b). -/
def matrixJetEquiv (R V m n : Type*) [Ring R] [AddCommGroup V] [Module R V] (a b : ℤ) :
    ((lattice R V a).matrix (m := m) (n := n)).Subquotient (lattice R V b).matrix ≃ₗ[R]
      (m → n → Finset.Ico a b → V) :=
  (Subquotient.matrixEquiv m n _ _).trans (LinearEquiv.piCongrRight fun _ ↦
    LinearEquiv.piCongrRight fun _ ↦ latticeQuotientEquiv R V a b)

@[simp] theorem matrixJetEquiv_mk {S V : Type*} [Ring S] [AddCommGroup V] [Module S V] (a b : ℤ)
    (X : (lattice S V a).matrix (m := m) (n := n)) (i : m) (j : n) (k : Finset.Ico a b) :
    matrixJetEquiv S V m n a b (Submodule.Quotient.mk X) i j k = (X.val i j).coeff k := by
  simp only [matrixJetEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  erw [Subquotient.matrixEquiv_mk, latticeQuotientEquiv_mk]

@[simp] theorem matrixJetEquiv_symm_single {S V : Type*} [Ring S] [AddCommGroup V]
    [Module S V] [DecidableEq m] [DecidableEq n] (a b : ℤ) (i : m) (j : n)
    (k : Finset.Ico a b) (v : V) :
    (matrixJetEquiv S V m n a b).symm (Pi.single i (Pi.single j (Pi.single k v))) =
      Submodule.Quotient.mk (⟨Matrix.single i j (HahnSeries.single k.val v), by
        intro r s
        by_cases hr : r = i
        · subst r
          by_cases hs : s = j
          · subst s
            simpa using single_mem_lattice (R := S) (Finset.mem_Ico.mp k.property).1 v
          · simp [Ne.symm hs]
        · simp [Ne.symm hr]⟩ : (lattice S V a).matrix (m := m) (n := n)) := by
  apply (matrixJetEquiv S V m n a b).injective
  rw [LinearEquiv.apply_symm_apply]
  funext r s d
  rw [matrixJetEquiv_mk]
  by_cases hr : r = i <;> by_cases hs : s = j <;>
    simp [Pi.single_apply, hr, hs, Ne.symm, HahnSeries.coeff_single,
      eq_comm]

end TauCeti.LaurentSeries
