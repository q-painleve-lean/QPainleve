/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import TauCeti.CategoryTheory.Linear.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Recognizing the morphism map of a scalar extension -/

public noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.LinearScalarExtension

variable {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    {D : Type*} [Category* D] [Preadditive D] [Linear S D]

/-- For an algebra given by a typeclass, identify the morphism space with
the tensor product formed using that same scalar action. -/
theorem exists_homEquiv_tmul (X Y : C) :
    ∃ e : ((mk X : LinearScalarExtension (algebraMap R S) C) ⟶ mk Y) ≃ₗ[S] S ⊗[R] (X ⟶ Y),
      ∀ (s : S) (f : X ⟶ Y), e (tmul s f) = s ⊗ₜ[R] f := by
  have h (φ : R →+* S) :
      letI := φ.toAlgebra
      ∃ e : ((mk X : LinearScalarExtension φ C) ⟶ mk Y) ≃ₗ[S] S ⊗[R] (X ⟶ Y),
        ∀ (s : S) (f : X ⟶ Y), e (tmul s f) = s ⊗ₜ[R] f :=
    ⟨homEquiv _ _, homEquiv_tmul⟩
  have he := h (algebraMap R S)
  rwa [toAlgebra_algebraMap] at he

/-- A linear comparison on tensor products which sends pure tensors to
scaled images detects bijectivity of the induced map of the scalar extension. -/
theorem bijective_lift_map_iff (F : C ⥤ D) [F.Additive]
    (hF : ∀ {X Y : C} (r : R) (f : X ⟶ Y), F.map (r • f) = algebraMap R S r • F.map f)
    (X Y : C) (b : S ⊗[R] (X ⟶ Y) →ₗ[S] (F.obj X ⟶ F.obj Y))
    (hb : ∀ f : X ⟶ Y, b (1 ⊗ₜ[R] f) = F.map f) :
    Function.Bijective ((lift F hF).map (X := mk X) (Y := mk Y)) ↔ Function.Bijective b := by
  obtain ⟨e, he⟩ := exists_homEquiv_tmul (R := R) (S := S) X Y
  have hmap : (liftHom F hF X Y).comp e.symm.toLinearMap = b := by
    refine LinearMap.ext_one_tmul fun f ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he,
      LinearEquiv.symm_apply_apply, liftHom_tmul, one_smul, he, hb]
  rw [← hmap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, e.symm.bijective.of_comp_iff]
  rfl

end TauCeti.LinearScalarExtension
