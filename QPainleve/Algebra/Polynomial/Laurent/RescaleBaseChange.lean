/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.Polynomial.Laurent.BaseChange
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Extension of rescaling-semilinear Laurent maps

A map semilinear for `T ↦ q T` extends uniquely along a coefficient
extension of its source. If the target is also extended and the old map
is bijective, the extension is bijective, with no flatness hypothesis.
-/

public noncomputable section

open LaurentPolynomial

namespace IsBaseChange

variable {R S M N M' N' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    [AddCommMonoid N] [Module R N] [Module R[T;T⁻¹] N] [IsScalarTower R R[T;T⁻¹] N]
    [AddCommMonoid M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    [Module S[T;T⁻¹] M'] [IsScalarTower S S[T;T⁻¹] M']
    [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
    [Module S[T;T⁻¹] N'] [IsScalarTower S S[T;T⁻¹] N']
    {u : M →ₗ[R] M'} (hu : IsBaseChange S u)
    (htu : ∀ x, u ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • u x)
    {v : N →ₗ[R] N'} (htv : ∀ x, v ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • v x)
    {q : Rˣ} (F : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] N)

local notation "qS" => Units.map (algebraMap R S : R →* S) q

/-- Extend a rescaling-semilinear operator, using only compatibility
with the variable on both sides. -/
def rescaleLift : M' →ₛₗ[(rescaleEquiv qS).toRingEquiv.toRingHom] N' :=
  hu.laurentLiftₛₗ (g := v.comp (F.restrictScalarsₛₗ (τ := RingHom.id R)
    (rescaleEquiv q).commutes)) htu (rescaleEquiv qS).toAlgHom (by
      intro x
      simp only [LinearMap.comp_apply]
      erw [LinearMap.restrictScalarsₛₗ_apply, LinearMap.restrictScalarsₛₗ_apply, F.map_smulₛₗ]
      change v (rescaleEquiv q (T 1) • F x) = rescaleEquiv qS (T 1) • v (F x)
      rw [rescaleEquiv_apply, rescaleEquiv_apply, rescale_T, rescale_T, zpow_one, zpow_one,
        mul_smul, mul_smul, TauCeti.laurentPolynomialC_smul, TauCeti.laurentPolynomialC_smul,
        map_smul, htv]
      exact (algebraMap_smul S (q : R) _).symm)

@[simp↓] theorem rescaleLift_apply (x : M) :
    hu.rescaleLift htu htv F (u x) = v (F x) := by
  unfold rescaleLift
  erw [laurentLiftₛₗ_apply, LinearMap.comp_apply, LinearMap.restrictScalarsₛₗ_apply]

/-- The extension is characterized by its values on the original module. -/
theorem eq_rescaleLift_iff (G : M' →ₛₗ[(rescaleEquiv qS).toRingEquiv.toRingHom] N') :
    G = hu.rescaleLift htu htv F ↔ ∀ x, v (F x) = G (u x) := by
  refine ⟨fun h x ↦ by rw [h, rescaleLift_apply], fun h ↦ ?_⟩
  have he := hu.algHom_ext
    (G.restrictScalarsₛₗ (τ := RingHom.id S) (rescaleEquiv qS).commutes)
    ((hu.rescaleLift htu htv F).restrictScalarsₛₗ (τ := RingHom.id S)
      (rescaleEquiv qS).commutes)
    (fun x ↦ by
      erw [LinearMap.restrictScalarsₛₗ_apply, LinearMap.restrictScalarsₛₗ_apply,
        rescaleLift_apply, h])
  ext x
  have hx := DFunLike.congr_fun he x
  erw [LinearMap.restrictScalarsₛₗ_apply, LinearMap.restrictScalarsₛₗ_apply] at hx
  exact hx

theorem bijective_rescaleLift (hv : IsBaseChange S v) (hF : Function.Bijective F) :
    Function.Bijective (hu.rescaleLift htu htv F) := by
  let f := F.restrictScalarsₛₗ (τ := RingHom.id R) (rescaleEquiv q).commutes
  have hf : ⇑f = F := LinearMap.coe_restrictScalarsₛₗ _ F
  let e := LinearEquiv.ofBijective f (hf.symm ▸ hF)
  let g := (hu.rescaleLift htu htv F).restrictScalarsₛₗ (τ := RingHom.id S)
    (rescaleEquiv qS).commutes
  have hg : ⇑g = hu.rescaleLift htu htv F := LinearMap.coe_restrictScalarsₛₗ _ _
  rw [← hg]
  apply (hu.bijective_iff_of_comp_eq (g := v.comp e.toLinearMap) g ?_).mpr (hv.comp_equiv e v)
  intro x
  change g (u x) = v (f x)
  rw [hg, hf, rescaleLift_apply]

end IsBaseChange
