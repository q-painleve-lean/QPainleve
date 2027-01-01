/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Punctured

/-! # Restriction to the torus of the projective line -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)

/-- A map injective over the torus is a monomorphism if its source
has no coordinate torsion on either chart. -/
theorem mono_of_injective_app_inf {M N : (P).Modules}
    (f : M ⟶ N) [(kernel f).IsQuasicoherent]
    (hr : ∀ i, IsSMulRegular Γ(M, D(i)) (affineCoordinate R i))
    (hf : Function.Injective (f.app (D(0) ⊓ D(1)))) : Mono f := by
  refine f.mono_of_forall_injective_app_basicOpen (isAffineOpen_basicOpen_coord R)
    (iSup_basicOpen_coord_eq_top R) (affineCoordinate R) hr fun i ↦ ?_
  rwa [basicOpen_affineCoordinate, Proj.basicOpen_mul]

end TauCeti.AlgebraicGeometry.projectiveLine
