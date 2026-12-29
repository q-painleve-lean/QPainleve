/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! # Tensor products of opposite twists on the projective line -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n

/-- Two twisting sheaves whose degrees sum to zero tensor to the unit. -/
@[expose, simps! hom inv]
noncomputable def twistingSheafTensorIsoUnit {m n : ℤ} (h : m + n = 0) :
    𝒪(m) ⊗ 𝒪(n) ≅ 𝟙_ (projectiveLine R).Modules :=
  Proj.twistingSheaf.tensorObjIso (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) m n ≪≫
    eqToIso (congrArg (fun d ↦ 𝒪(d)) h) ≪≫ (Proj.unitIsoTwistingSheafZero _).symm

end TauCeti.AlgebraicGeometry.projectiveLine
