/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Comparison

/-! # Proper support after base change -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (p : Y ⟶ X)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finN" =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

variable {S T : Scheme.{u}} (f : X ⟶ S) {p} {q : Y ⟶ T} {g : T ⟶ S}
    (H : IsPullback p q f g)

local notation "I" => IdealSheafData.comap (annihilator M finM) p
local notation "J" => annihilator (Functor.obj (pullback p) M) finN

include H

/-- Properness over the base is preserved on the actual scheme-theoretic
support of the pulled module. -/
theorem isProper_support_of_isPullback [IsProper ((M.annihilator finM).subschemeι ≫ f)] :
    IsProper ((J).subschemeι ≫ q) := by
  have : IsProper ((I).subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      ((M.annihilator finM).isPullback_subschemeMap_comap f H) inferInstance
  rw [← IdealSheafData.inclusion_subschemeι (comap_annihilator_le M p),
    Category.assoc]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
