/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Map
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap

/-! # Transport of center coordinates, shifts and periods -/

public noncomputable section

open Multiplicative TauCeti TauCeti.SplitTorus

namespace QPainleve.Toric

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R : Type*} [CommRing R] (e : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (t : ι → Rˣ)

/-- The center coordinates use the negative of the torus coordinates.
Pull back their characters along the given integral equivalence. -/
def transportCenters : κ → Rˣ :=
  -torusPointMap e.toLinearMap (-t)

omit [Fintype κ] [DecidableEq ι] in
theorem transportCenters_apply (i : κ) :
    transportCenters e t i = -torusCharacter (-t) (e (Pi.single i 1)) := by
  rw [transportCenters, Pi.neg_apply, torusPointMap_apply]
  rfl

omit [DecidableEq ι] in
/-- The signed coordinates describe pullback on the full character group. -/
@[simp] theorem torusCharacter_neg_transportCenters (x : κ → ℤ) :
    torusCharacter (-transportCenters e t) x = torusCharacter (-t) (e x) := by
  simp [transportCenters]

@[simp] theorem transportCenters_symm :
    transportCenters e.symm (transportCenters e t) = t := by
  rw [transportCenters, transportCenters, neg_neg, ← MonoidHom.comp_apply,
    ← torusPointMap_comp, LinearEquiv.comp_symm, torusPointMap_id, MonoidHom.id_apply, neg_neg]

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

omit [Fintype κ] [DecidableEq ι] in
/-- Multiplying the center coordinates by any torus point multiplies their
transports by the pullback of that point. -/
theorem transportCenters_mul (s : ι → Rˣ) :
    transportCenters e (s * t) = (fun j ↦ torusCharacter s (e (Pi.single j 1))) *
      transportCenters e t := by
  rw [transportCenters, ← mul_neg, map_mul, transportCenters, ← mul_neg]
  congr 1
  funext j
  rw [torusPointMap_apply]
  rfl

/-- A one-parameter shift of the original centers becomes the dual shift. -/
theorem transportCenters_zpow_mul (q : Rˣ) (h : ι → ℤ) :
    transportCenters e ((fun i ↦ q ^ h i) * t) =
      (fun j ↦ q ^ e.symm.dotProductContragredient h j) * transportCenters e t := by
  rw [transportCenters_mul]
  congr 1
  funext j
  rw [torusCharacter_zpow]
  congr 1
  change h ⬝ᵥ e (Pi.single j 1) = _
  simpa using (e.symm.dotProductContragredient_apply_dotProduct h (Pi.single j 1)).symm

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
