/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Basic

/-! # The obstruction sequence for a pair of linear maps

For maps with a common domain, the cokernel of the pair surjects
onto the product of the two cokernels. The remaining obstruction is
the difference of the two lifts modulo the sum of the kernels.
-/

public section

open Function Submodule

namespace LinearMap

variable {R W P Q : Type*} [Ring R] [AddCommGroup W] [Module R W]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : W →ₗ[R] P) (g : W →ₗ[R] Q)

/-- Read the two individual obstruction classes of a simultaneous class. -/
def cokernelProdToProd :
    ((P × Q) ⧸ range (f.prod g)) →ₗ[R] (P ⧸ range f) × (Q ⧸ range g) :=
  (f.quotientRangeProdFst g).prod ((f.prod g).cokerToCokerComp (snd R P Q))

@[simp] theorem cokernelProdToProd_mk (z : P × Q) :
    cokernelProdToProd f g (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk z.1, Submodule.Quotient.mk z.2) :=
  Prod.ext (quotientRangeProdFst_mk f g z) (cokerToCokerComp_mk (f.prod g) (snd R P Q) z)

theorem surjective_cokernelProdToProd : Surjective (cokernelProdToProd f g) := by
  rintro ⟨⟨x⟩, ⟨y⟩⟩
  exact ⟨Submodule.Quotient.mk (x, y), cokernelProdToProd_mk f g (x, y)⟩

/-- The simultaneous class supported on the second component. -/
def toCokernelProd : W →ₗ[R] ((P × Q) ⧸ range (f.prod g)) :=
  f.quotientRangeProdInr g ∘ₗ ((range (g.comp (ker f).subtype)).mkQ ∘ₗ g)

@[simp] theorem toCokernelProd_apply (w : W) :
    toCokernelProd f g w = Submodule.Quotient.mk (0, g w) :=
  quotientRangeProdInr_mk f g (g w)

/-- The difference of two lifts represents their simultaneous class. -/
theorem toCokernelProd_sub_eq_mk (u v : W) :
    toCokernelProd f g (v - u) = Submodule.Quotient.mk (f u, g v) := by
  symm
  rw [toCokernelProd_apply, Submodule.Quotient.eq]
  exact ⟨u, by simp [Prod.mk_sub_mk]⟩

/-- The ambiguity in the difference of lifts is the sum of the kernels. -/
theorem ker_toCokernelProd : ker (toCokernelProd f g) = ker f ⊔ ker g := by
  rw [toCokernelProd, ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr
    (injective_quotientRangeProdInr f g)), ker_comp, ker_mkQ, range_comp, range_subtype,
    comap_map_eq]

/-- A class is represented by a difference of lifts if and only if both
individual obstruction classes vanish. -/
theorem exact_toCokernelProd_cokernelProdToProd :
    Function.Exact (toCokernelProd f g) (cokernelProdToProd f g) := by
  intro q
  constructor
  · obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [cokernelProdToProd_mk, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    change x ∈ range f ∧ y ∈ range g → _
    rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact ⟨v - u, toCokernelProd_sub_eq_mk f g u v⟩
  · rintro ⟨w, rfl⟩
    rw [toCokernelProd_apply, cokernelProdToProd_mk, Prod.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact ⟨zero_mem _, mem_range_self g w⟩

/-- The obstruction left after both individual cokernels have been removed
is the common domain modulo the sum of the two kernels. -/
noncomputable def quotientSupKerEquivKerCokernelProdToProd :
    (W ⧸ (ker f ⊔ ker g)) ≃ₗ[R] ker (cokernelProdToProd f g) :=
  (Submodule.quotEquivOfEq _ _ (ker_toCokernelProd f g).symm).trans
    ((toCokernelProd f g).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (exact_toCokernelProd_cokernelProdToProd f g).linearMap_ker_eq.symm))

@[simp] theorem quotientSupKerEquivKerCokernelProdToProd_mk (x : W) :
    (quotientSupKerEquivKerCokernelProdToProd f g (Submodule.Quotient.mk x)).val =
      toCokernelProd f g x := by
  rfl

@[simp] theorem quotientSupKerEquivKerCokernelProdToProd_symm_mk (u v : W)
    (h : Submodule.Quotient.mk (f u, g v) ∈ ker (cokernelProdToProd f g)) :
    (quotientSupKerEquivKerCokernelProdToProd f g).symm
      ⟨Submodule.Quotient.mk (f u, g v), h⟩ = Submodule.Quotient.mk (v - u) := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (toCokernelProd_sub_eq_mk f g u v).symm

end LinearMap
