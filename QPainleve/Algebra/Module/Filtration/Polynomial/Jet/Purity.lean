/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Basic
public import TauCeti.RingTheory.Pure.Basic
import Mathlib.RingTheory.Regular.Category

/-! # Purity of the coordinate on the positive lattice -/

public noncomputable section

open scoped Pointwise
open Polynomial Module

open Submodule

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

variable (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
variable {c : {i // 0 < b i} → ℤ}

local notation "pRows" => fun i : Pos ↦ positiveStep ha hs i (c i)
local notation "E" => (⨅ i : Pos, positiveStep ha hs i (c i))

include hz in
/-- Flat first jets make multiplication by the coordinate universally
injective on the positive lattice, even without any exhaustivity. -/
theorem isPure_X_iInf_positiveStep
    (hl : Function.Surjective (Subquotient.restriction (pRows) (fun i ↦ z • (pRows) i)))
    [Flat R (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))] :
    (Algebra.lsmul R R ↥E z).IsPure := by
  let e : QuotSMulTop z ↥E ≃ₗ[R] ∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)) := by
    have e := positiveStepJetEquiv ha hs hz hl 1
    rw [pow_one] at e
    exact e.trans (LinearEquiv.piCongrRight fun i ↦
      subquotientEquivOfEq _ _ _ _ (by rw [one_smul]) rfl)
  have := Flat.of_linearEquiv e
  exact LinearMap.isPure_of_exact_of_flat (g :=
    (z • (⊤ : Submodule R[X] ↥E)).mkQ.restrictScalars R)
    (fun _ _ h ↦ Subtype.ext (hz.1 (congrArg Subtype.val h)))
    (LinearMap.exact_lsmul_mkQ_smul_top ↥E z)
    (mkQ_surjective (z • (⊤ : Submodule R[X] ↥E)))

end QPainleve
