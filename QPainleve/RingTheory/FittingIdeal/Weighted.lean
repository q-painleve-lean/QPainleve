/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.FittingIdeal.QuotientSMulTop
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-! # Minors after adding an ideal multiple of the ambient module -/

public section

open scoped TensorProduct
open Module LinearMap TauCeti

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) (I : Ideal R) {k : ℕ}

private theorem minorsIdeal_sup_smul_top_of_free [Free R M] (hk : k ≤ finrank R M) :
    (N ⊔ I • (⊤ : Submodule R M)).minorsIdeal k =
      ⨆ j : ℕ, I ^ j * N.minorsIdeal (k - j) := by
  let ψ := (I • (⊤ : Submodule R (M ⧸ N))).mkQ ∘ₗ N.mkQ
  have he : Function.Surjective ψ := (mkQ_surjective _).comp N.mkQ_surjective
  have heq : ker ψ = N ⊔ I • ⊤ := by
    unfold ψ
    rw [ker_comp, ker_mkQ, comap_smul_top_of_surjective I _ N.mkQ_surjective,
      ker_mkQ, sup_comm]
  have h := fittingIdeal_eq_minorsIdeal_ker he (finrank R M - k)
  rw [heq, Nat.sub_sub_self hk, fittingIdeal_quotient_smul_top] at h
  rw [← h]
  refine iSup_congr fun j ↦ ?_
  rw [fittingIdeal_eq_minorsIdeal_ker N.mkQ_surjective, ker_mkQ,
    add_comm j, ← Nat.sub_sub, Nat.sub_sub_self hk]

/-- Minors of a submodule enlarged by I times the ambient module are the
sum of the smaller minors weighted by the complementary powers of I.
The index need only be bounded by the local ranks. -/
theorem minorsIdeal_sup_smul_top_eq_iSup [Projective R M]
    (hk : ∀ p, k ≤ rankAtStalk (R := R) M p) :
    (N ⊔ I • (⊤ : Submodule R M)).minorsIdeal k =
      ⨆ j : ℕ, I ^ j * N.minorsIdeal (k - j) := by
  apply Ideal.eq_of_localization_maximal
  intro m hm
  let S := Localization.AtPrime m
  have : Free S (S ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have he := hk ⟨m, hm.isPrime⟩
  rw [rankAtStalk_eq_finrank_tensorProduct] at he
  rw [← minorsIdeal_baseChange, baseChange_sup, baseChange_smul, baseChange_top,
    minorsIdeal_sup_smul_top_of_free _ _ he, Ideal.map_iSup]
  simp only [Ideal.map_mul, Ideal.map_pow, minorsIdeal_baseChange]

end Submodule
