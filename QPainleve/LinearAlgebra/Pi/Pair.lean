/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pi.Projection
import TauCeti.LinearAlgebra.Pi

/-! # Splitting off two coordinates from a dependent product -/

public noncomputable section

namespace LinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {a b : ι} (hab : a ≠ b)

local notation "s" => (fun i ↦ i = a ∨ i = b)
local notation "t" => {i : ι // ¬ (i = a ∨ i = b)}

/-- Split off the indicated coordinates, retaining the original indices
on the remaining factors. -/
def piPairProdCompl : (∀ i, M i) ≃ₗ[R] (M a × M b) × (∀ i : t, M i.val) := by
  classical
  let x : Subtype s := ⟨a, Or.inl rfl⟩
  let y : Subtype s := ⟨b, Or.inr rfl⟩
  have he : x ≠ y := fun h ↦ hab (congrArg Subtype.val h)
  exact (piEquivPiSubtypeProd R s M).trans
    (LinearEquiv.prodCongr (piPairOfSubsingleton R (fun i : Subtype s ↦ M i.val) he (by
      intro i hi hj
      exact False.elim (i.prop.elim (fun h ↦ hi (Subtype.ext h)) (fun h ↦ hj (Subtype.ext h)))))
      (LinearEquiv.refl R _))

@[simp] theorem piPairProdCompl_apply (x : ∀ i, M i) :
    piPairProdCompl R M hab x = ((x a, x b), fun i : t ↦ x i.val) := by
  simp only [piPairProdCompl, trans_apply, prodCongr_apply, piPairOfSubsingleton_apply,
    piEquivPiSubtypeProd_apply, refl_apply]

@[simp] theorem piPairProdCompl_symm_apply_left (x : (M a × M b) × (∀ i : t, M i.val)) :
    (piPairProdCompl R M hab).symm x a = x.1.1 := by
  simpa only [piPairProdCompl_apply] using congrArg (fun z ↦ z.1.1)
    ((piPairProdCompl R M hab).apply_symm_apply x)

@[simp] theorem piPairProdCompl_symm_apply_right (x : (M a × M b) × (∀ i : t, M i.val)) :
    (piPairProdCompl R M hab).symm x b = x.1.2 := by
  simpa only [piPairProdCompl_apply] using congrArg (fun z ↦ z.1.2)
    ((piPairProdCompl R M hab).apply_symm_apply x)

@[simp] theorem piPairProdCompl_symm_apply_compl (x : (M a × M b) × (∀ i : t, M i.val)) (i : t) :
    (piPairProdCompl R M hab).symm x i.val = x.2 i := by
  simpa only [piPairProdCompl_apply] using congrArg (fun z ↦ z.2 i)
    ((piPairProdCompl R M hab).apply_symm_apply x)

/-- Splitting a family of linear equations into the selected pair and its complement. -/
theorem piPairProdCompl_comp_pi {E : Type*} [AddCommMonoid E] [Module R E]
    (f : ∀ i, E →ₗ[R] M i) :
    (piPairProdCompl R M hab).toLinearMap.comp (LinearMap.pi f) =
      ((f a).prod (f b)).prod (LinearMap.pi fun i : t ↦ f i.val) :=
  LinearMap.ext fun x ↦ piPairProdCompl_apply R _ hab (LinearMap.pi f x)

end LinearEquiv
