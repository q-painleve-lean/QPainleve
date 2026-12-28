/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial
public import QPainleve.RingTheory.Flat.GeometricFiber
import QPainleve.RingTheory.TensorProduct.ScalarAction
import Mathlib.Algebra.Polynomial.Basis

/-! # The eigenvalue test on arbitrary localizations of a relative affine line -/

public section

open Polynomial TensorProduct

universe u

namespace Module

variable {R : Type u} {B K M : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
    (S : Submonoid R[X]) [IsLocalization S B]
    [Field K] [IsAlgClosed K] [Algebra R K] [AddCommGroup M]

include S

/-- On a localized affine line, testing the original coordinate against
every scalar still detects flatness after extending coefficients. -/
theorem flat_tensor_localization_polynomial_iff [Module (B ⊗[R] K) M] :
    Flat (B ⊗[R] K) M ↔ ∀ c : K, IsSMulRegular M
      (algebraMap R[X] B X ⊗ₜ[R] (1 : K) - (1 : B) ⊗ₜ[R] c) := by
  let F := R[X] ⊗[R] K
  let G := B ⊗[R] K
  let ψ : F →ₐ[R] G :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R[X] B) (AlgHom.id R K)
  let : Algebra F G := ψ.toAlgebra
  have : IsScalarTower R[X] F G := .of_algebraMap_eq fun p ↦ by
    change (algebraMap R[X] B p ⊗ₜ[R] (1 : K) : G) = ψ (p ⊗ₜ[R] 1)
    unfold ψ
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid F S) G :=
    IsLocalization.tensorProduct_tensorProduct R K S B (by
      ext k
      change ψ (1 ⊗ₜ[R] k) = (1 ⊗ₜ[R] k : G)
      unfold ψ
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl)
  let : Module F M := Module.compHom M (algebraMap F G)
  have : IsScalarTower F G M := IsScalarTower.of_compHom F G M
  rw [flat_iff_of_isLocalization G (Algebra.algebraMapSubmonoid F S),
    flat_polynomial_tensor_iff]
  refine forall_congr' fun c ↦ ?_
  rw [← isSMulRegular_algebraMap_iff G]
  change IsSMulRegular M (ψ _) ↔ _
  rw [map_sub]
  unfold ψ
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one]
  rfl

variable [Module R M] [Module B M] [IsScalarTower R B M]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The eigenvalue test can be made on the ordinary extension of the underlying
module over the coefficient ring, with no choice of fibre coordinates. -/
theorem flat_fiber_localization_polynomial_iff :
    Flat (B ⊗[R] K) ((B ⊗[R] K) ⊗[B] M) ↔
      ∀ (c : K) (x : K ⊗[R] M),
        (Algebra.lsmul R R M (algebraMap R[X] B X)).baseChange K x = c • x → x = 0 := by
  rw [flat_tensor_localization_polynomial_iff S]
  have hf := (TensorProduct.isBaseChange B M (B ⊗[R] K)).restrictScalars_of_isPushout
    (R := R) (R' := K)
  refine forall_congr' fun c ↦ hf.isSMulRegular_sub_iff_baseChange
    (b := algebraMap B (B ⊗[R] K) (algebraMap R[X] B X)) ?_ c
  intro x
  rw [algebraMap_smul (B ⊗[R] K), LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    map_smul]

/-- For a finitely presented module on a localization of the affine line,
projectivity is equivalent to base flatness and absence of eigenvectors
of the coordinate on every geometric fibre. -/
theorem projective_localization_polynomial_iff [FinitePresentation B M] :
    Projective B M ↔ Flat R M ∧ ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra R L],
      ∀ (c : L) (x : L ⊗[R] M),
        (Algebra.lsmul R R M (algebraMap R[X] B X)).baseChange L x = c • x → x = 0 := by
  constructor
  · intro h
    have : Flat R[X] B := IsLocalization.flat B S
    have : Flat R B := Flat.trans R R[X] B
    refine ⟨Flat.trans R B M, fun L _ _ _ ↦ ?_⟩
    exact (flat_fiber_localization_polynomial_iff S).mp inferInstance
  · rintro ⟨hm, h⟩
    have : Flat B M := Flat.of_flat_geometricFiber (R := R)
      fun L _ _ _ ↦ (flat_fiber_localization_polynomial_iff S).mpr (h L)
    exact Flat.projective_of_finitePresentation

end Module
