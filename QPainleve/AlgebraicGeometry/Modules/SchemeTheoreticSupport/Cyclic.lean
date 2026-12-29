/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Comparison
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Annihilator

/-! # The defect of base change on scheme-theoretic supports -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (p : Y ⟶ X)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finN" =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

local notation "I" => IdealSheafData.comap (annihilator M finM) p

/-- The comparison has an ideal of exponent at most n wherever the
pullback needs at most n generators locally. -/
theorem ker_annihilator_inclusion_pow_eq_bot {n : ℕ}
    (h : ((pullback p).obj M).fittingIdeal finN n = ⊤) :
    (IdealSheafData.inclusion (comap_annihilator_le M p)).ker ^ n = ⊥ := by
  apply Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le _ (I).subschemeι
  rw [IdealSheafData.inclusion_subschemeι, IdealSheafData.ker_subschemeι,
    IdealSheafData.ker_subschemeι]
  exact annihilator_pullback_pow_le_comap M p h

end AlgebraicGeometry.Scheme.Modules
