/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Pi

/-! # Obstructions to lifting a family of linear equations in two groups

A class in the simultaneous cokernel restricts to a pair of classes.
When both vanish there is a remaining obstruction, measured by the
difference of the lifts modulo the sum of the two kernels.
-/

public section

open Function Submodule

namespace LinearMap

variable {ι R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (a : ∀ i, W →ₗ[R] P i) (p : ι → Prop)

local notation "D" => LinearMap.pi a
local notation "F" => LinearMap.pi fun i : Subtype p ↦ a (Subtype.val i)
local notation "G" => LinearMap.pi fun i : {i // ¬p i} ↦ a (Subtype.val i)

/-- Restrict a class of right hand sides to the two groups of equations. -/
def cokernelPiToProd :
    ((∀ i, P i) ⧸ range D) →ₗ[R]
      ((∀ i : Subtype p, P i.val) ⧸ range F) × ((∀ i : {i // ¬p i}, P i.val) ⧸ range G) :=
  ((D).cokerToCokerComp (LinearMap.pi fun i : Subtype p ↦ proj i.val)).prod
    ((D).cokerToCokerComp (LinearMap.pi fun i : {i // ¬p i} ↦ proj i.val))

@[simp] theorem cokernelPiToProd_mk (y : ∀ i, P i) :
    cokernelPiToProd a p (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk fun i : Subtype p ↦ y i.val,
        Submodule.Quotient.mk fun i : {i // ¬p i} ↦ y i.val) := by
  exact Prod.ext
    (cokerToCokerComp_mk (D) (LinearMap.pi fun i : Subtype p ↦ proj i.val) y)
    (cokerToCokerComp_mk (D) (LinearMap.pi fun i : {i // ¬p i} ↦ proj i.val) y)

/-- Any two local obstruction classes admit a common representative. -/
theorem surjective_cokernelPiToProd : Surjective (cokernelPiToProd a p) := by
  classical
  rintro ⟨⟨u⟩, ⟨v⟩⟩
  let e := LinearEquiv.piEquivPiSubtypeProd R p P
  refine ⟨Submodule.Quotient.mk (e.symm (u, v)), ?_⟩
  rw [cokernelPiToProd_mk]
  have h := e.apply_symm_apply (u, v)
  rw [LinearEquiv.piEquivPiSubtypeProd_apply] at h
  exact congrArg ((range F).mkQ.prodMap (range G).mkQ) h

variable [DecidablePred p]

/-- Class supported on the second group of equations, obtained from one
vector. Its sign corresponds to subtracting the first lift from the second. -/
def toCokernelPi : W →ₗ[R] ((∀ i, P i) ⧸ range D) :=
  (range D).mkQ ∘ₗ LinearMap.pi fun i ↦ if p i then 0 else a i

@[simp] theorem toCokernelPi_apply (w : W) :
    toCokernelPi a p w = Submodule.Quotient.mk (fun i ↦ if p i then 0 else a i w) := by
  change Submodule.Quotient.mk (fun i ↦ (if p i then 0 else a i) w) = _
  congr 1
  funext i
  split <;> rfl

/-- Two lifts determine the simultaneous class by their difference. -/
theorem toCokernelPi_sub_eq_mk (u v : W) (y : ∀ i, P i)
    (hu : ∀ i, p i → a i u = y i) (hv : ∀ i, ¬p i → a i v = y i) :
    toCokernelPi a p (v - u) = Submodule.Quotient.mk y := by
  rw [toCokernelPi_apply, Submodule.Quotient.eq]
  refine ⟨-u, ?_⟩
  funext i
  by_cases h : p i
  · simp [h, hu i h]
  · simp [h, hv i h]

/-- The comparison of lifts vanishes exactly on the sum of the two kernels. -/
theorem ker_toCokernelPi : ker (toCokernelPi a p) = ker F ⊔ ker G := by
  ext w
  rw [mem_ker, toCokernelPi_apply, Submodule.Quotient.mk_eq_zero, mem_sup]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, w - x, ?_, by abel⟩
    · exact mem_ker.mpr (funext fun i ↦ (congrFun hx i.val).trans (ite_eq_left i.prop))
    · rw [mem_ker, map_sub, sub_eq_zero]
      exact funext fun i ↦ ((congrFun hx i.val).trans (ite_eq_right i.prop)).symm
  · rintro ⟨x, hx, z, hz, rfl⟩
    refine ⟨x, funext fun i ↦ ?_⟩
    by_cases h : p i
    · rw [ite_eq_left h]
      exact congrFun (mem_ker.mp hx) ⟨i, h⟩
    · have hzi : a i z = 0 := congrFun (mem_ker.mp hz) ⟨i, h⟩
      rw [ite_eq_right h, map_add, hzi, add_zero, pi_apply]

/-- A simultaneous class comes from a difference of lifts precisely when
its two restrictions vanish. -/
theorem exact_toCokernelPi_cokernelPiToProd :
    Function.Exact (toCokernelPi a p) (cokernelPiToProd a p) := by
  intro q
  constructor
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [cokernelPiToProd_mk, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨v - u, toCokernelPi_sub_eq_mk a p u v y (fun i h ↦ congrFun hu ⟨i, h⟩)
      (fun i h ↦ congrFun hv ⟨i, h⟩)⟩
  · rintro ⟨w, rfl⟩
    rw [toCokernelPi_apply, cokernelPiToProd_mk, Prod.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact ⟨⟨0, funext fun i ↦ by simp [i.prop]⟩, ⟨w, funext fun i ↦ by simp [i.prop]⟩⟩

end LinearMap
