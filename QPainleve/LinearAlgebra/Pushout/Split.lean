/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pushout.Basic
import QPainleve.LinearAlgebra.Prod.Skew
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# Splitting a pushout along an extension

If the right leg extends over the left, the pushout splits as the cokernel
of the left leg and the right module. The extension is a choice. The
cokernel coordinate of the splitting does not depend on it.
-/

public noncomputable section

open Submodule

namespace LinearMap.Pushout

variable {R A M N : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : A →ₗ[R] M) (g : A →ₗ[R] N)
    (b : M →ₗ[R] N) (h : b.comp f = g)

local notation "e" => LinearEquiv.skewProd (LinearEquiv.refl R M) (LinearEquiv.refl R N) b

/-- Split the pushout using an extension of the right leg across the left one. -/
def equivProdOfComp : Pushout f g ≃ₗ[R] (M ⧸ range f) × N :=
  (quotEquivOfEq _ (((range f).prod ⊥).comap (e).toLinearMap)
    (by
      have hr := LinearEquiv.range_prod_eq_comap_skewProd
        (.refl R M) (.refl R N) b f (-g) (by simp [h])
      rw [LinearEquiv.refl_toLinearMap, id_comp] at hr
      exact hr)).trans
    (quotientComapProdBotEquivOfSupEqTop (e).toLinearMap (range f) (by
      rw [LinearEquiv.range, top_sup_eq]))

local notation "E" => equivProdOfComp f g b h

@[simp] theorem equivProdOfComp_mk (z : M × N) :
    E (Submodule.Quotient.mk z) = (Submodule.Quotient.mk z.1, z.2 + b z.1) := by
  rw [equivProdOfComp, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    quotientComapProdBotEquivOfSupEqTop_mk]
  rfl

@[simp] theorem equivProdOfComp_inl (x : M) :
    E (inl f g x) = (Submodule.Quotient.mk x, b x) := by
  simpa only [map_zero, add_zero, zero_add, ← inl_add_inr] using
    equivProdOfComp_mk f g b h (x, 0)

@[simp] theorem equivProdOfComp_inr (y : N) : E (inr f g y) = (0, y) := by
  simpa only [map_zero, zero_add, add_zero, Submodule.Quotient.mk_zero, ← inl_add_inr] using
    equivProdOfComp_mk f g b h (0, y)

@[simp] theorem equivProdOfComp_symm_mk (x : M) (y : N) :
    (E).symm (Submodule.Quotient.mk x, y) = inl f g x + inr f g (y - b x) := by
  apply (E).symm_apply_eq.mpr
  rw [inl_add_inr, equivProdOfComp_mk, sub_add_cancel]

/-- The extension gives a retraction of the right injection. -/
def retract : Pushout f g →ₗ[R] N :=
  lift f g b LinearMap.id (by rw [h, id_comp])

@[simp] theorem retract_inl (x : M) : retract f g b h (inl f g x) = b x :=
  lift_inl ..

@[simp] theorem retract_inr (y : N) : retract f g b h (inr f g y) = y :=
  lift_inr ..

/-- The second coordinate of the splitting is the retraction. -/
theorem snd_equivProdOfComp (z : Pushout f g) : (E z).2 = retract f g b h z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (range (f.prod (-g))).mkQ_surjective z
  rw [mkQ_apply, ← inl_add_inr, map_add, map_add, equivProdOfComp_inl, equivProdOfComp_inr,
    retract_inl, retract_inr, Prod.snd_add]

/-- The first coordinate is independent of the chosen extension. -/
theorem fst_equivProdOfComp_eq (b' : M →ₗ[R] N) (h' : b'.comp f = g) (z : Pushout f g) :
    (E z).1 = (equivProdOfComp f g b' h' z).1 := by
  obtain ⟨x, rfl⟩ := (range (f.prod (-g))).mkQ_surjective z
  rw [mkQ_apply, equivProdOfComp_mk, equivProdOfComp_mk]

/-- Exactly the cokernel of the left leg is lost when the pushout is
mapped to the right module by the extension. -/
def cokerEquivKerRetract : (M ⧸ range f) ≃ₗ[R] ker (retract f g b h) :=
  ((Function.Exact.inl_snd (R := R) (M := M ⧸ range f) (N := N)).linearEquivOfInjective
    LinearMap.inl_injective).trans <|
    (kerEquivOfComp (E) (LinearEquiv.refl R N)
        (LinearMap.ext fun z ↦ (snd_equivProdOfComp f g b h z).symm)).symm

@[simp] theorem coe_cokerEquivKerRetract_mk (x : M) :
    (cokerEquivKerRetract f g b h (Submodule.Quotient.mk x)).val =
      inl f g x - inr f g (b x) := by
  rw [cokerEquivKerRetract, LinearEquiv.trans_apply,
    coe_kerEquivOfComp_symm_apply, Function.Exact.coe_linearEquivOfInjective_apply,
    LinearMap.inl_apply, equivProdOfComp_symm_mk, zero_sub, map_neg, sub_eq_add_neg]

end LinearMap.Pushout
