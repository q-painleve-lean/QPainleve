/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Exact
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-! # Obstructions to lifting a family of linear equations in two groups

A class in the simultaneous cokernel restricts to a pair of classes.
When both vanish there is a remaining obstruction, measured by the
difference of the lifts modulo the sum of the two kernels.
-/

public noncomputable section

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

open Classical in
/-- Split the simultaneous cokernel into the cokernel of the pair of grouped maps. -/
def quotientRangePiEquivSubtypeProd :
    ((∀ i, P i) ⧸ range D) ≃ₗ[R]
      (((∀ i : Subtype p, P i.val) × (∀ i : {i // ¬p i}, P i.val)) ⧸ range ((F).prod (G))) :=
  cokerEquivOfComp (LinearEquiv.refl R W) (LinearEquiv.piEquivPiSubtypeProd R p P)
    (LinearMap.ext fun w ↦ LinearEquiv.piEquivPiSubtypeProd_apply R p P ((D) w))

@[simp] theorem quotientRangePiEquivSubtypeProd_mk (y : ∀ i, P i) :
    quotientRangePiEquivSubtypeProd a p (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (fun i : Subtype p ↦ y i.val,
        fun i : {i // ¬p i} ↦ y i.val) := by
  rw [quotientRangePiEquivSubtypeProd, cokerEquivOfComp_mk, LinearEquiv.piEquivPiSubtypeProd_apply]

@[simp] theorem quotientRangePiEquivSubtypeProd_symm_mk [DecidablePred p]
    (z : (∀ i : Subtype p, P i.val) × (∀ i : {i // ¬p i}, P i.val)) :
    (quotientRangePiEquivSubtypeProd a p).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((LinearEquiv.piEquivPiSubtypeProd R p P).symm z) := by
  apply (quotientRangePiEquivSubtypeProd a p).injective
  rw [LinearEquiv.apply_symm_apply, quotientRangePiEquivSubtypeProd_mk,
    ← LinearEquiv.piEquivPiSubtypeProd_apply R p P, LinearEquiv.apply_symm_apply]

@[simp] theorem cokernelProdToProd_quotientRangePiEquivSubtypeProd (q : (∀ i, P i) ⧸ range D) :
    cokernelProdToProd (F) (G) (quotientRangePiEquivSubtypeProd a p q) =
      cokernelPiToProd a p q := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [quotientRangePiEquivSubtypeProd_mk, cokernelProdToProd_mk, cokernelPiToProd_mk]

/-- Any two local obstruction classes admit a common representative. -/
theorem surjective_cokernelPiToProd : Surjective (cokernelPiToProd a p) := by
  simpa only [Function.comp_def, cokernelProdToProd_quotientRangePiEquivSubtypeProd] using
    (surjective_cokernelProdToProd (F) (G)).comp (quotientRangePiEquivSubtypeProd a p).surjective

/-- Class supported on the second group of equations, obtained from one
vector. Its sign corresponds to subtracting the first lift from the second. -/
def toCokernelPi : W →ₗ[R] ((∀ i, P i) ⧸ range D) :=
  (quotientRangePiEquivSubtypeProd a p).symm.toLinearMap ∘ₗ toCokernelProd (F) (G)

@[simp↓] theorem quotientRangePiEquivSubtypeProd_toCokernelPi (w : W) :
    quotientRangePiEquivSubtypeProd a p (toCokernelPi a p w) = toCokernelProd (F) (G) w :=
  (quotientRangePiEquivSubtypeProd a p).apply_symm_apply _

@[simp] theorem toCokernelPi_apply [DecidablePred p] (w : W) :
    toCokernelPi a p w = Submodule.Quotient.mk (fun i ↦ if p i then 0 else a i w) := by
  rw [toCokernelPi, comp_apply, LinearEquiv.coe_toLinearMap, toCokernelProd_apply,
    quotientRangePiEquivSubtypeProd_symm_mk]
  congr 1
  funext i
  rw [LinearEquiv.piEquivPiSubtypeProd_symm_apply]
  by_cases h : p i <;> simp [h]

/-- Two lifts determine the simultaneous class by their difference. -/
theorem toCokernelPi_sub_eq_mk (u v : W) (y : ∀ i, P i)
    (hu : ∀ i, p i → a i u = y i) (hv : ∀ i, ¬p i → a i v = y i) :
    toCokernelPi a p (v - u) = Submodule.Quotient.mk y := by
  apply (quotientRangePiEquivSubtypeProd a p).injective
  rw [quotientRangePiEquivSubtypeProd_toCokernelPi, toCokernelProd_sub_eq_mk,
    quotientRangePiEquivSubtypeProd_mk]
  congr 1
  exact Prod.ext (funext fun i ↦ hu i i.property) (funext fun i ↦ hv i i.property)

/-- The comparison of lifts vanishes exactly on the sum of the two kernels. -/
theorem ker_toCokernelPi : ker (toCokernelPi a p) = ker F ⊔ ker G := by
  rw [toCokernelPi, LinearEquiv.ker_comp, ker_toCokernelProd]

/-- A simultaneous class comes from a difference of lifts precisely when
its two restrictions vanish. -/
theorem exact_toCokernelPi_cokernelPiToProd :
    Function.Exact (toCokernelPi a p) (cokernelPiToProd a p) := by
  refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl R W)
    (e₂ := quotientRangePiEquivSubtypeProd a p) (e₃ := LinearEquiv.refl R _)
    (g₁₂ := toCokernelProd (F) (G)) (g₂₃ := cokernelProdToProd (F) (G)) ?_ ?_).mp
    (exact_toCokernelProd_cokernelProdToProd (F) (G))
  · exact LinearMap.ext fun w ↦ (quotientRangePiEquivSubtypeProd_toCokernelPi a p w).symm
  · exact LinearMap.ext (cokernelProdToProd_quotientRangePiEquivSubtypeProd a p)

end LinearMap
