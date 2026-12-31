/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pushout.Split

/-!
# Two copies of a module identified on a submodule

In the pushout of two copies of the inclusion of `S` into `M`, the sum
of the representatives lies in `M` and their relative position is recorded
by the residue of the first representative modulo `S`.
-/

public noncomputable section

open Submodule

namespace LinearMap.Pushout

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (S : Submodule R M)

local notation "W" => Pushout S.subtype S.subtype
local notation "L" => inl S.subtype S.subtype
local notation "D" => inr S.subtype S.subtype

/-- Two copies of the same element agree exactly on the gluing submodule. -/
theorem inl_subtype_eq_inr_iff (x : M) : L x = D x ↔ x ∈ S := by
  rw [inl_eq_inr_iff]
  simp

/-- The extra summand in the pushout of two copies of a submodule inclusion. -/
def equivProdOfSubtype : W ≃ₗ[R] M × (M ⧸ S) :=
  (equivProdOfComp S.subtype S.subtype LinearMap.id rfl).trans <|
    (LinearEquiv.prodComm R _ _).trans <|
      LinearEquiv.prodCongr (.refl R M) (quotEquivOfEq _ _ S.range_subtype)

@[simp] theorem equivProdOfSubtype_mk (z : M × M) :
    equivProdOfSubtype S (Submodule.Quotient.mk z) = (z.1 + z.2, Submodule.Quotient.mk z.1) := by
  simp [equivProdOfSubtype, add_comm]

@[simp] theorem equivProdOfSubtype_inl (x : M) :
    equivProdOfSubtype S (L x) = (x, Submodule.Quotient.mk x) := by
  simp [equivProdOfSubtype]

@[simp] theorem equivProdOfSubtype_inr (x : M) :
    equivProdOfSubtype S (D x) = (x, 0) := by
  simp [equivProdOfSubtype]

@[simp] theorem equivProdOfSubtype_symm_mk (x y : M) :
    (equivProdOfSubtype S).symm (x, Submodule.Quotient.mk y) = L y + D (x - y) := by
  apply (equivProdOfSubtype S).symm_apply_eq.mpr
  simp

/-- The difference between the two copies generates the extra summand as
the element varies. -/
theorem equivProdOfSubtype_sub (x : M) :
    equivProdOfSubtype S (L x - D x) = (0, Submodule.Quotient.mk x) := by
  simp

/-- Annihilators of differences are computed before taking the pushout. -/
theorem smul_inl_sub_inr_eq_zero_iff (x : M) (r : R) :
    r • (L x - D x) = 0 ↔ r • x ∈ S := by
  rw [smul_sub, ← map_smul, ← map_smul, sub_eq_zero, inl_subtype_eq_inr_iff]

/-- Passing to the common module by adding representatives loses the residue
coordinate, even after embedding the common module into a larger one. -/
theorem ker_lift_subtype_of_injective {N : Type*} [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (hi : Function.Injective i) :
    ker (lift S.subtype S.subtype i i rfl) =
      ker (retract S.subtype S.subtype LinearMap.id rfl) := by
  have he : lift S.subtype S.subtype i i rfl =
      i.comp (retract S.subtype S.subtype LinearMap.id rfl) := by
    apply hom_ext <;> intro x <;> simp
  rw [he, ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr hi)]

end LinearMap.Pushout
