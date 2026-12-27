/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Map
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap

import QPainleve.LinearAlgebra.Basis.DiagonalTorus

/-! # Transport of center coordinates, shifts and periods -/

public noncomputable section

open Multiplicative TauCeti TauCeti.SplitTorus

namespace QPainleve.Toric

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] {R : Type*} [CommRing R]

section

variable (f : (κ → ℤ) →ₗ[ℤ] (ι → ℤ)) (t : ι → Rˣ)

/-- The center coordinates use the negative of the torus coordinates.
Pull back their characters along the given integral map. -/
def transportCenters : κ → Rˣ :=
  -torusPointMap f (-t)

theorem transportCenters_apply (i : κ) :
    transportCenters f t i = -torusCharacter (-t) (f (Pi.single i 1)) := by
  rw [transportCenters, Pi.neg_apply, torusPointMap_apply]

/-- The signed coordinates describe pullback on the full character group. -/
@[simp] theorem torusCharacter_neg_transportCenters [Fintype κ] (x : κ → ℤ) :
    torusCharacter (-transportCenters f t) x = torusCharacter (-t) (f x) := by
  simp [transportCenters]

@[simp] theorem transportCenters_id [DecidableEq ι] :
    transportCenters (LinearMap.id : Module.End ℤ (ι → ℤ)) t = t := by
  rw [transportCenters, torusPointMap_id, MonoidHom.id_apply, neg_neg]

/-- The transformation is natural in the coefficient ring. -/
@[simp] theorem map_transportCenters {S : Type*} [CommRing S] (g : R →+* S) (i : κ) :
    Units.map (g : R →* S) (transportCenters f t i) =
      transportCenters f (fun j ↦ Units.map (g : R →* S) (t j)) i := by
  simp [transportCenters_apply, Units.map_neg, map_torusCharacter]
  rfl

/-- Multiplying the center coordinates by any torus point multiplies their
transports by the pullback of that point. -/
theorem transportCenters_mul (s : ι → Rˣ) :
    transportCenters f (s * t) = (fun j ↦ torusCharacter s (f (Pi.single j 1))) *
      transportCenters f t := by
  rw [transportCenters, ← mul_neg, map_mul, transportCenters, ← mul_neg]
  congr 1
  funext j
  rw [torusPointMap_apply]

/-- A one-parameter shift pulls back by evaluation on the images of the basis vectors. -/
theorem transportCenters_zpow_mul (q : Rˣ) (h : ι → ℤ) :
    transportCenters f ((fun i ↦ q ^ h i) * t) =
      (fun j ↦ q ^ (h ⬝ᵥ f (Pi.single j 1))) * transportCenters f t := by
  rw [transportCenters_mul]
  simp only [torusCharacter_zpow, dotProduct]

/-- Pulling back a change of torus origin evaluates the same character on the new charges. -/
theorem transportCenters_translate {N : Type*} [AddCommGroup N]
    (v : ι → N) (γ : Multiplicative N →* Rˣ) :
    transportCenters f ((fun i ↦ γ (ofAdd (v i))) * t) =
      (fun j ↦ γ (ofAdd (Fintype.linearCombination ℤ v (f (Pi.single j 1))))) *
        transportCenters f t := by
  classical
  let χ := γ.comp (Fintype.linearCombination ℤ v).toAddMonoidHom.toMultiplicative
  rw [transportCenters_mul]
  congr 1
  funext j
  simpa [χ, Fintype.linearCombination_apply_single] using
    torusCharacter_of_pi_single χ (f (Pi.single j 1))

/-- Any corresponding pair of relations has the same signed period. -/
theorem periodMap_transportCenters [Fintype κ] {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    {v : ι → N} {w : κ → P} (y : (Fintype.linearCombination ℤ w).ker)
    (x : (Fintype.linearCombination ℤ v).ker) (hxy : f y.val = x.val) :
    periodMap w (transportCenters f t) (ofAdd y) = periodMap v t (ofAdd x) := by
  rw [periodMap_apply, periodMap_apply]
  change torusCharacter (-transportCenters f t)⁻¹ y.val = torusCharacter (-t)⁻¹ x.val
  rw [torusCharacter_inv, torusCharacter_inv, torusCharacter_neg_transportCenters, hxy]

end

/-- Center transport is contravariant in the character lattice. -/
theorem transportCenters_comp [Fintype κ] {ν : Type*} [DecidableEq ν]
    (f : (κ → ℤ) →ₗ[ℤ] (ι → ℤ)) (g : (ν → ℤ) →ₗ[ℤ] (κ → ℤ)) (t : ι → Rˣ) :
    transportCenters (f ∘ₗ g) t = transportCenters g (transportCenters f t) := by
  rw [transportCenters, torusPointMap_comp, MonoidHom.comp_apply, transportCenters,
    transportCenters, neg_neg]

/-- Pulling back centers along a composite marking acts in reverse order. -/
theorem transportCenters_trans [Fintype κ] {ν : Type*} [DecidableEq ν]
    (e₁ : (ν → ℤ) ≃ₗ[ℤ] (κ → ℤ)) (e₂ : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (t : ι → Rˣ) :
    transportCenters (e₁.trans e₂).toLinearMap t =
      transportCenters e₁.toLinearMap (transportCenters e₂.toLinearMap t) :=
  transportCenters_comp e₂.toLinearMap e₁.toLinearMap t

section

variable [Fintype κ] [DecidableEq ι] (e : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (t : ι → Rˣ)

@[simp↓] theorem transportCenters_refl :
    transportCenters (LinearEquiv.refl ℤ (ι → ℤ)).toLinearMap t = t :=
  transportCenters_id t

@[simp] theorem transportCenters_symm :
    transportCenters e.symm.toLinearMap (transportCenters e.toLinearMap t) = t := by
  rw [← transportCenters_comp, LinearEquiv.comp_symm, transportCenters_id]

@[simp] theorem transportCenters_apply_symm (s : κ → Rˣ) :
    transportCenters e.toLinearMap (transportCenters e.symm.toLinearMap s) = s :=
  transportCenters_symm e.symm s

/-- For an equivalence the pulled back shift is the contragredient of the inverse. -/
theorem transportCenters_equiv_zpow_mul (q : Rˣ) (h : ι → ℤ) :
    transportCenters e.toLinearMap ((fun i ↦ q ^ h i) * t) =
      (fun j ↦ q ^ e.symm.dotProductContragredient h j) * transportCenters e.toLinearMap t := by
  rw [transportCenters_zpow_mul]
  congr 1
  funext j
  congr 1
  simpa using (e.symm.dotProductContragredient_apply_dotProduct h (Pi.single j 1)).symm

end

end QPainleve.Toric
