/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Map
public import Mathlib.LinearAlgebra.Matrix.Dual

/-! # Transport of center coordinates, shifts and periods -/

public noncomputable section

open Multiplicative TauCeti TauCeti.SplitTorus

namespace QPainleve.Toric

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R : Type*} [CommRing R] (e : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (t : ι → Rˣ)

/-- Transport shifts by the dual integral change of exponents. -/
def transportShift : (ι → ℤ) ≃ₗ[ℤ] (κ → ℤ) :=
  (dotProductEquiv ℤ ι).trans (e.dualMap.trans (dotProductEquiv ℤ κ).symm)

@[simp] theorem transportShift_dotProduct (h : ι → ℤ) (x : κ → ℤ) :
    transportShift e h ⬝ᵥ x = h ⬝ᵥ e x := by
  rw [← dotProductEquiv_apply_apply, transportShift, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply,
    dotProductEquiv_apply_apply]

theorem transportShift_apply (h : ι → ℤ) (i : κ) :
    transportShift e h i = h ⬝ᵥ e (Pi.single i 1) := by
  simpa using transportShift_dotProduct e h (Pi.single i 1)

/-- The center coordinates use the negative of the torus coordinates.
Pull back their characters along the given integral equivalence. -/
def transportCenters : κ → Rˣ :=
  fun i ↦ -torusCharacter (-t) (e (Pi.single i 1))

omit [Fintype κ] [DecidableEq ι] in
theorem transportCenters_apply (i : κ) :
    transportCenters e t i = -torusCharacter (-t) (e (Pi.single i 1)) := by rfl

omit [Fintype κ] [DecidableEq ι] in
/-- The signed coordinates describe pullback on the full character group. -/
theorem neg_transportCenters [Finite κ] :
    -transportCenters e t = freeAbelianPiCharEquiv
      ((freeAbelianPiCharEquiv.symm (-t)).comp e.toAddEquiv.toAddMonoidHom.toMultiplicative) := by
  funext i
  rw [Pi.neg_apply, transportCenters_apply, neg_neg, freeAbelianPiCharEquiv_apply]
  change _ = freeAbelianPiCharEquiv.symm (-t) (ofAdd (e (Pi.single i 1)))
  rw [freeAbelianPiCharEquiv_symm_apply_ofAdd, torusCharacter_def]

omit [DecidableEq ι] in
@[simp] theorem torusCharacter_neg_transportCenters (x : κ → ℤ) :
    torusCharacter (-transportCenters e t) x = torusCharacter (-t) (e x) := by
  rw [neg_transportCenters, torusCharacter_def, ← freeAbelianPiCharEquiv_symm_apply_ofAdd,
    MulEquiv.symm_apply_apply]
  change freeAbelianPiCharEquiv.symm (-t) (ofAdd (e x)) = _
  rw [freeAbelianPiCharEquiv_symm_apply_ofAdd, torusCharacter_def]

@[simp] theorem transportCenters_symm :
    transportCenters e.symm (transportCenters e t) = t := by
  funext i
  simp [transportCenters_apply, torusCharacter_single]

@[simp] theorem transportCenters_apply_symm (s : κ → Rˣ) :
    transportCenters e (transportCenters e.symm s) = s :=
  transportCenters_symm e.symm s

omit [Fintype κ] [DecidableEq ι] in
/-- The transformation is natural in the coefficient ring. -/
@[simp] theorem map_transportCenters {S : Type*} [CommRing S] (f : R →+* S) (i : κ) :
    Units.map (f : R →* S) (transportCenters e t i) =
      transportCenters e (fun j ↦ Units.map (f : R →* S) (t j)) i := by
  simp [transportCenters_apply, Units.map_neg, map_torusCharacter]
  rfl

/-- A one-parameter shift of the original centers becomes the dual shift. -/
theorem transportCenters_zpow_mul (q : Rˣ) (h : ι → ℤ) :
    transportCenters e ((fun i ↦ q ^ h i) * t) =
      (fun j ↦ q ^ transportShift e h j) * transportCenters e t := by
  funext j
  rw [transportCenters_apply, Pi.mul_apply, transportCenters_apply, ← mul_neg,
    torusCharacter_mul, torusCharacter_zpow, transportShift_apply, mul_neg]
  rfl

omit [DecidableEq ι] in
/-- Any corresponding pair of relations has the same signed period. -/
theorem periodMap_transportCenters {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    {v : ι → N} {w : κ → P} (y : (Fintype.linearCombination ℤ w).ker)
    (x : (Fintype.linearCombination ℤ v).ker) (hxy : e y.val = x.val) :
    periodMap w (transportCenters e t) (ofAdd y) = periodMap v t (ofAdd x) := by
  rw [periodMap_apply, periodMap_apply]
  change torusCharacter (-transportCenters e t)⁻¹ y.val = torusCharacter (-t)⁻¹ x.val
  rw [torusCharacter_inv, torusCharacter_inv, torusCharacter_neg_transportCenters, hxy]

end QPainleve.Toric
