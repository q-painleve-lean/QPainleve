/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Comap
public import QPainleve.RingTheory.AdicCompletion.BoundedQuotient

/-!
# Scalar flags on a bounded quotient before and after completion

The flags are linear over the coefficient ring. The operators may be
semilinear in the adic parameter. Agreement on the bounded quotient
suffices to preserve the scalar and rank conditions.
-/

public noncomputable section

open Submodule

namespace AdicCompletion

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {f : M →ₗ[A] N} {I : Ideal A} {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule A N) ≤ LinearMap.range f)
    {T : Module.End R N} {U : Module.End R (AdicCompletion I N)}

variable
    (hU : ((LinearMap.range (map I f)).restrictScalars A).restrictScalars R ≤
      (((LinearMap.range (map I f)).restrictScalars A).restrictScalars R).comap U)
    (he : ∀ x, U (of I N x) - of I N (T x) ∈
      ((LinearMap.range (map I f)).restrictScalars A).restrictScalars R)
    {r : ℕ} (c : Fin r → R) (d : Fin r → ℕ)

local notation "completedRange" => Submodule.restrictScalars R
  (Submodule.restrictScalars A (LinearMap.range (map I f)))
local notation "j" => LinearMap.restrictScalars R (of I N)

/-- Completing the upper endpoint identifies ordered scalar flags
above a bounded image with flags above its completed image. -/
def scalarFlagEquiv (hk : I ^ k • (⊤ : Submodule A N) ≤ LinearMap.range f)
    (hU : completedRange ≤ (completedRange).comap U)
    (he : ∀ x, U (of I N x) - of I N (T x) ∈ completedRange) :
    {L // IsScalarFlag T c d ((LinearMap.range f).restrictScalars R) ⊤ L} ≃
      {G // IsScalarFlag U c d completedRange ⊤ G} :=
  LinearMap.scalarFlagSupMapEquiv j le_top (Q := completedRange)
    (by ext x; exact mem_range_map_iff_of_eval_eq hk (eval_of I N k x))
    (by
      rw [Submodule.map_top, sup_comm]
      have h := congrArg (Submodule.restrictScalars R) (range_of_sup_range_map hk)
      rw [restrictScalars_sup, restrictScalars_top] at h
      exact h)
    hU (fun x _ ↦ he x) c d

@[simp] theorem scalarFlagEquiv_apply (L) (i) :
    (scalarFlagEquiv c d hk hU he L).val i = completedRange ⊔ (L.val i).map j := by
  erw [scalarFlagEquiv, LinearMap.scalarFlagSupMapEquiv_apply]

@[simp] theorem scalarFlagEquiv_symm_apply (G) (i) :
    ((scalarFlagEquiv c d hk hU he).symm G).val i = (G.val i).comap j := by
  erw [scalarFlagEquiv, LinearMap.scalarFlagSupMapEquiv_symm_apply]

/-- At every stage of the completed flag a single residue suffices
to test membership. -/
theorem mem_scalarFlagEquiv_iff_of_eval_eq (L) (i)
    {x : AdicCompletion I N} {y : N} (hy : eval I N k x = Submodule.Quotient.mk y) :
    x ∈ (scalarFlagEquiv c d hk hU he L).val i ↔ y ∈ L.val i := by
  have hd : x - of I N y ∈ (scalarFlagEquiv c d hk hU he L).val i :=
    ((scalarFlagEquiv c d hk hU he L).property.mem_Icc i).1 (ker_eval_le_range_map hk
      (by rw [LinearMap.mem_ker, map_sub, eval_of, mkQ_apply, hy, sub_self]))
  have h : ((scalarFlagEquiv c d hk hU he L).val i).comap j = L.val i := by
    rw [← scalarFlagEquiv_symm_apply hk hU he c d, Equiv.symm_apply_apply]
  rw [← h, mem_comap, LinearMap.restrictScalars_apply]
  simpa only [sub_add_cancel] using
    ((scalarFlagEquiv c d hk hU he L).val i).add_mem_iff_right (y := of I N y) hd

@[simp↓] theorem of_mem_scalarFlagEquiv_iff (L) (i) (y : N) :
    of I N y ∈ (scalarFlagEquiv c d hk hU he L).val i ↔ y ∈ L.val i :=
  mem_scalarFlagEquiv_iff_of_eval_eq hk hU he c d L i (eval_of I N k y)

end AdicCompletion
