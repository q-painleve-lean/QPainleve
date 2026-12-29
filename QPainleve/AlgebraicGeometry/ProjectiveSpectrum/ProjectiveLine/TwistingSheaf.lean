/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! # Opposite twists on the projective line -/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [CommRing k]

local notation "P" => projectiveLine k
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

/-- Opposite twists on the projective line tensor to the structure sheaf. -/
noncomputable def twistingSheafTensorNegIso (a : ℤ) : 𝒪(a) ⊗ 𝒪(-a) ≅ 𝟙_ (P).Modules :=
  Proj.twistingSheaf.tensorObjIso (coord k) (coord_mem k) (iSup_basicOpen_coord_eq_top k) a (-a) ≪≫
    eqToIso (by rw [add_neg_cancel]) ≪≫ (Proj.unitIsoTwistingSheafZero 𝒜).symm

end TauCeti.AlgebraicGeometry.projectiveLine
