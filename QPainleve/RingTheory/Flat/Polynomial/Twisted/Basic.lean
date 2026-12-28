/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Localization
public import TauCeti.RingTheory.Pure.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import QPainleve.LinearAlgebra.End.TwistedCommute.Fiber.Eigenvalue
import TauCeti.LinearAlgebra.TensorProduct.Tower
import QPainleve.Algebra.Ring.Units
import QPainleve.RingTheory.Pure.Polynomial
import QPainleve.RingTheory.Pure.ScalarAction

/-! # Projectivity for a twisted shift on a localized affine line -/

public section

open Polynomial TensorProduct

universe u

namespace Module

variable {R : Type u} {B M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
    (S : Submonoid R[X]) [IsLocalization S B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    {q : R} {F : Module.End R M}

local notation "z" => (algebraMap R[X] B X)

include S

/-- At a field fibre with injective shift and parameter of infinite order,
flatness reduces to injectivity of the coordinate. Finite generation is
required only on the chosen fibre. -/
theorem flat_fiber_iff_of_twisted_commute {K : Type*} [Field K] [Algebra R K]
    [Module.Finite (B ⊗[R] K) ((B ⊗[R] K) ⊗[B] M)]
    (hq : ¬ IsOfFinOrder (algebraMap R K q))
    (h : ∀ x, F (z • x) = q • z • F x)
    (hf : Function.Injective (F.baseChange K)) :
    Flat (B ⊗[R] K) ((B ⊗[R] K) ⊗[B] M) ↔
      Function.Injective ((Algebra.lsmul R R M z).baseChange K) := by
  have : Algebra.EssFiniteType R[X] B := .of_isLocalization B S
  have : Algebra.EssFiniteType R B := .comp R R[X] B
  let L := AlgebraicClosure K
  have : IsNoetherianRing (L ⊗[R] B) := Algebra.EssFiniteType.isNoetherianRing L _
  have : IsNoetherianRing (B ⊗[R] L) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm R L B).toRingEquiv
  have hfin : Module.Finite (B ⊗[R] L) ((B ⊗[R] L) ⊗[B] M) := by
    let ψ := Algebra.TensorProduct.map (AlgHom.id B B) (IsScalarTower.toAlgHom R K L)
    let coeff : Algebra (B ⊗[R] K) (B ⊗[R] L) := ψ.toAlgebra
    have tower : IsScalarTower B (B ⊗[R] K) (B ⊗[R] L) :=
      .of_algebraMap_eq fun b ↦ (ψ.commutes b).symm
    exact Module.Finite.equiv (AlgebraTensorModule.cancelBaseChange B (B ⊗[R] K)
      (B ⊗[R] L) (B ⊗[R] L) M)
  have hi (g : Module.End R M) :
      Function.Injective (g.baseChange L) ↔ Function.Injective (g.baseChange K) :=
    (g.injective_lTensor_baseChange_iff K L).symm.trans
      (FaithfullyFlat.lTensor_injective_iff_injective K L (g.baseChange K))
  have hl : ¬ IsOfFinOrder (algebraMap R L q) := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact mt (Function.Injective.isOfFinOrder_iff (f := (algebraMap K L).toMonoidHom)
      (algebraMap K L).injective).mp hq
  rw [← Flat.iff_flat_tensorProduct_map (T := L), flat_fiber_localization_polynomial_iff S,
    ← hi (Algebra.lsmul R R M z)]
  refine ⟨fun hg ↦ ?_, End.eq_zero_of_twisted_commute_baseChange hl ((hi F).mpr hf) h⟩
  rw [injective_iff_map_eq_zero]
  exact fun x hx ↦ hg 0 x (hx.trans (zero_smul _ x).symm)

/-- A finitely presented module with a fibrewise injective shift is
projective exactly when it is base flat and multiplication by the
coordinate is universally injective over the base. The shift need not
extend to any ring endomorphism of the chosen localization. -/
theorem projective_iff_of_twisted_commute [FinitePresentation B M]
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1))
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (F.baseChange K))
    (h : ∀ x, F (z • x) = q • z • F x) :
    Projective B M ↔ Flat R M ∧ (Algebra.lsmul R R M z).IsPure := by
  constructor
  · intro hm
    refine ⟨((projective_localization_polynomial_iff S).mp hm).1, ?_⟩
    have : Flat R[X] B := IsLocalization.flat B S
    have hp := (isPure_lsmul_iff_contentIdeal_eq_top (X : R[X])).mpr contentIdeal_X
    have he : Algebra.lsmul R R B z = Algebra.lsmul R R B (X : R[X]) :=
      LinearMap.ext fun _ ↦ IsScalarTower.algebraMap_smul B _ _
    apply LinearMap.IsPure.lsmul_of_flat
    rw [he]
    exact hp.lsmul_of_flat
  · rintro ⟨hm, hz⟩
    have : Flat B M := by
      apply Flat.of_flat_geometricFiber (R := R)
      intro K _ _ _
      refine (flat_fiber_iff_of_twisted_commute S ?_ h (hf K)).mpr (hz.lTensor_injective K)
      intro hk
      obtain ⟨n, hn, he⟩ := hk.exists_pow_eq_one
      exact (Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R K)).ne_zero (sub_eq_zero.mpr he)
    exact Flat.projective_of_finitePresentation

end Module
