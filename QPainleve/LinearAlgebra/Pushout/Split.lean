/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pushout.Basic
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
  (cokerEquivOfComp (f := f.prod (-g)) (g := (LinearMap.inl R M N).comp f)
    (.refl R A) (e) (by ext <;> simp [← h])).trans <|
    (quotEquivOfEq _ ((range f).prod (⊥ : Submodule R N)) (by
      rw [range_comp, Submodule.map_inl])).trans <|
      (quotientProdEquiv (range f) (⊥ : Submodule R N)).trans <|
        LinearEquiv.prodCongr (.refl R (M ⧸ range f)) (quotEquivOfEqBot (⊥ : Submodule R N) rfl)

local notation "E" => equivProdOfComp f g b h

@[simp] theorem equivProdOfComp_mk (z : M × N) :
    E (Submodule.Quotient.mk z) = (Submodule.Quotient.mk z.1, z.2 + b z.1) := by
  simp [equivProdOfComp]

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

@[simp] theorem equivProdOfComp_symm_zero_left (y : N) :
    (E).symm (0, y) = inr f g y :=
  (E).symm_apply_eq.mpr (equivProdOfComp_inr f g b h y).symm

/-- The extension gives a retraction of the right injection. -/
def retract : Pushout f g →ₗ[R] N :=
  lift f g b LinearMap.id (by rw [h, id_comp])

/-- The retraction adds the extended left representative to the right one. -/
@[simp] theorem retract_mk (z : M × N) :
    retract f g b h (Submodule.Quotient.mk z) = b z.1 + z.2 :=
  lift_mk ..

@[simp] theorem retract_inl (x : M) : retract f g b h (inl f g x) = b x :=
  lift_inl ..

@[simp] theorem retract_inr (y : N) : retract f g b h (inr f g y) = y :=
  lift_inr ..

/-- On the left injection the retraction recovers the chosen extension. -/
@[simp] theorem retract_comp_inl : (retract f g b h).comp (inl f g) = b :=
  lift_comp_inl ..

/-- The retraction splits the right injection. -/
@[simp] theorem retract_comp_inr : (retract f g b h).comp (inr f g) = LinearMap.id :=
  lift_comp_inr ..

/-- Embedding the target of the retraction preserves its kernel. -/
theorem ker_lift_of_injective {B : Type*} [AddCommGroup B] [Module R B]
    (i : N →ₗ[R] B) (hi : Function.Injective i) :
    ker (lift f g (i.comp b) i (by rw [comp_assoc, h])) = ker (retract f g b h) := by
  have he : lift f g (i.comp b) i (by rw [comp_assoc, h]) = i.comp (retract f g b h) := by
    apply hom_ext <;> intro x <;> simp
  rw [he, ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr hi)]

/-- The second coordinate of the splitting is the retraction. -/
theorem snd_equivProdOfComp (z : Pushout f g) : (E z).2 = retract f g b h z := by
  refine induction_on f g z fun x y ↦ ?_
  rw [map_add, map_add, equivProdOfComp_inl, equivProdOfComp_inr, retract_inl, retract_inr,
    Prod.snd_add]

/-- The first coordinate is independent of the chosen extension. -/
theorem fst_equivProdOfComp_eq (b' : M →ₗ[R] N) (h' : b'.comp f = g) (z : Pushout f g) :
    (E z).1 = (equivProdOfComp f g b' h' z).1 := by
  refine induction_on f g z fun x y ↦ ?_
  rw [inl_add_inr, equivProdOfComp_mk, equivProdOfComp_mk]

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

@[simp] theorem cokerEquivKerRetract_symm_apply (z : ker (retract f g b h)) :
    (cokerEquivKerRetract f g b h).symm z = (E z.val).1 := by
  obtain ⟨x, rfl⟩ := (cokerEquivKerRetract f g b h).surjective z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearEquiv.symm_apply_apply, coe_cokerEquivKerRetract_mk, map_sub,
    equivProdOfComp_inl, equivProdOfComp_inr, Prod.fst_sub, sub_zero]

end LinearMap.Pushout
