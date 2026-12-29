/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing

/-! # Surjectivity of the gluing map and its kernel -/

public noncomputable section

open Function Submodule

namespace LinearMap

variable {ι W R : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

/-- The gluing equation is solvable for every right hand side precisely when
the simultaneous quotient map is surjective, even for noninjective edges. -/
theorem surjective_gluingDifference_iff :
    Surjective (gluingDifference p) ↔ Surjective (LinearMap.pi fun i ↦ (range (p i)).mkQ) := by
  rw [← range_eq_top, ← range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  exact (cokernelGluingDifferenceEquiv p).toEquiv.subsingleton_congr

/-- An injective gluing problem has the common intersection as its solution module. -/
def kerGluingDifferenceEquivIInf (hp : ∀ i, Injective (p i)) :
    ker (gluingDifference p) ≃ₗ[R] ↥(⨅ i, range (p i)) :=
  kerGluingDifferenceEquiv p hp ≪≫ₗ LinearEquiv.ofEq _ _ (by simp [ker_pi])

@[simp] theorem kerGluingDifferenceEquivIInf_apply (hp : ∀ i, Injective (p i))
    (x : ker (gluingDifference p)) :
    (kerGluingDifferenceEquivIInf p hp x).val = x.val.1 := by
  simp [kerGluingDifferenceEquivIInf]

@[simp] theorem fst_kerGluingDifferenceEquivIInf_symm_apply (hp : ∀ i, Injective (p i))
    (x : ↥(⨅ i, range (p i))) :
    ((kerGluingDifferenceEquivIInf p hp).symm x).val.1 = x.val :=
  fst_kerGluingDifferenceEquiv_symm_apply p hp _

@[simp] theorem apply_snd_kerGluingDifferenceEquivIInf_symm_apply (hp : ∀ i, Injective (p i))
    (x : ↥(⨅ i, range (p i))) (i : ι) :
    p i (((kerGluingDifferenceEquivIInf p hp).symm x).val.2 i) = x.val :=
  apply_snd_kerGluingDifferenceEquiv_symm_apply p hp _ i

end LinearMap
