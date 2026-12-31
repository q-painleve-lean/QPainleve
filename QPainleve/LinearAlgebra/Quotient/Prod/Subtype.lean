/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import QPainleve.LinearAlgebra.Pi.Subtype

/-! # Eliminating a subfamily of linear equations -/

public section

namespace LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) (p : ι → Prop)

local notation "F" => LinearMap.pi (fun i : Subtype p ↦ f i.val)
local notation "G" => LinearMap.pi (fun i : {i // ¬p i} ↦ f i.val)

/-- A finite cokernel for the whole family suffices to test
solvability on a subfamily by finite-module criteria. -/
theorem finite_quotient_range_pi_subtype
    (h : Module.Finite R ((∀ i, N i) ⧸ range (LinearMap.pi f))) :
    Module.Finite R ((∀ i : Subtype p, N i.val) ⧸ range F) := by
  classical
  have := Module.Finite.equiv (cokerEquivOfComp (f := LinearMap.pi f) (g := (F).prod (G))
    (LinearEquiv.refl R M) _ (piEquivPiSubtypeProd_comp_pi f p))
  exact Module.Finite.of_surjective _ (surjective_quotientRangeProdFst (F) (G))

/-- If the selected equations can always be solved, the residual
equations on their common kernel have the same cokernel as the full system. -/
noncomputable def quotientRangePiEquivSubtype (h : Function.Surjective F) :
    ((∀ i, N i) ⧸ range (LinearMap.pi f)) ≃ₗ[R]
      ((∀ i : {i // ¬p i}, N i.val) ⧸ range ((G) ∘ₗ (F).ker.subtype)) := by
  classical
  exact (cokerEquivOfComp (f := LinearMap.pi f) (g := (F).prod (G))
    (LinearEquiv.refl R M) _ (piEquivPiSubtypeProd_comp_pi f p)).trans
      (quotientRangeProdEquiv _ _ h).symm

/-- Subtract any lift of the selected coordinates before restricting to the other rows. -/
theorem quotientRangePiEquivSubtype_mk_of_lift (h : Function.Surjective F)
    (y : ∀ i, N i) (x : M) (hx : ∀ i : Subtype p, f i.val x = y i.val) :
    quotientRangePiEquivSubtype f p h (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (fun i : {i // ¬p i} ↦ y i.val - f i.val x) := by
  classical
  have he : (fun i : Subtype p ↦ y i.val) = (F) x := (funext hx).symm
  rw [quotientRangePiEquivSubtype, LinearEquiv.trans_apply]
  erw [cokerEquivOfComp_mk, LinearEquiv.piEquivPiSubtypeProd_apply, he,
    quotientRangeProdEquiv_symm_mk]
  rfl

/-- For a representative split into two blocks the first block supplies its own lift. -/
@[simp] theorem quotientRangePiEquivSubtype_mk [DecidablePred p] (h : Function.Surjective F)
    (x : M) (y : ∀ i : {i // ¬p i}, N i.val) :
    quotientRangePiEquivSubtype f p h (Submodule.Quotient.mk
      ((LinearEquiv.piEquivPiSubtypeProd R p N).symm ((F) x, y))) =
      Submodule.Quotient.mk (y - (G) x) := by
  have he := (LinearEquiv.piEquivPiSubtypeProd R p N).apply_symm_apply ((F) x, y)
  rw [LinearEquiv.piEquivPiSubtypeProd_apply] at he
  erw [quotientRangePiEquivSubtype_mk_of_lift f p h _ x
    (fun i ↦ congrFun (congrArg Prod.fst he).symm i)]
  exact congrArg Submodule.Quotient.mk
    (congrArg (fun z ↦ z - (G) x) (congrArg Prod.snd he))

open scoped Classical in
/-- The inverse inserts zeros on the selected coordinates. -/
@[simp] theorem quotientRangePiEquivSubtype_symm_mk (h : Function.Surjective F)
    (y : ∀ i : {i // ¬p i}, N i.val) :
    (quotientRangePiEquivSubtype f p h).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((LinearEquiv.piEquivPiSubtypeProd R p N).symm (0, y)) := by
  simp only [quotientRangePiEquivSubtype, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, quotientRangeProdEquiv_apply_mk]
  exact cokerEquivOfComp_symm_mk _ _ _ _

end LinearMap
