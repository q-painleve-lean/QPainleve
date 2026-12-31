/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-! # Restricting paired maps to a kernel -/

public section

namespace LinearMap

/-- On the kernel of the first component, a pair factors through the second inclusion. -/
theorem inr_comp_restrict_ker {R M P Q : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (f : M →ₗ[R] P) (g : M →ₗ[R] Q) :
    (inr R P Q).comp (g.comp f.ker.subtype) = (f.prod g).comp f.ker.subtype :=
  LinearMap.ext fun x ↦ Prod.ext (mem_ker.mp x.prop).symm rfl

variable {R M P Q : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] P) (g : M →ₗ[R] Q)

/-- Restricting the second map to the kernel of the first preserves the
simultaneous solutions. -/
def kerProdEquivKerCompSubtype :
    ker (f.prod g) ≃ₗ[R] ker (g.comp (ker f).subtype) :=
  (LinearEquiv.ofEq _ _ (ker_prod f g)).trans <|
    (Submodule.submoduleOfEquivInf (ker g) (ker f)).symm.trans <|
      LinearEquiv.ofEq _ _ (ker_comp _ _).symm

@[simp] theorem coe_kerProdEquivKerCompSubtype_apply (x : ker (f.prod g)) :
    (f.kerProdEquivKerCompSubtype g x).val.val = x.val := by rfl

@[simp] theorem coe_kerProdEquivKerCompSubtype_symm_apply (x : ker (g.comp (ker f).subtype)) :
    ((f.kerProdEquivKerCompSubtype g).symm x).val = x.val.val := by rfl

end LinearMap
