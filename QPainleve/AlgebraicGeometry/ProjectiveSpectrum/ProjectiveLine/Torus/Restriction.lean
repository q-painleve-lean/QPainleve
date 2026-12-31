/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Punctured
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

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
  refine f.mono_of_forall_injective_app (isAffineOpen_basicOpen_coord R)
    (iSup_basicOpen_coord_eq_top R) fun i ↦ ?_
  have hD := isAffineOpen_basicOpen_coord R i
  have hinj : Function.Injective (((kernel.ι f) ≫ f).app D(i)) := by
    apply Hom.injective_app_of_injective_app_basicOpen _ hD.isCompact
      (IsSMulRegular.of_injective ((kernel.ι f).appₗ D(i))
        (by rw [Hom.coe_appₗ]; exact (kernel.ι f).app_injective_of_mono _) (hr i))
    rw [basicOpen_affineCoordinate, Proj.basicOpen_mul, Hom.comp_app]
    exact hf.comp ((kernel.ι f).app_injective_of_mono _)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  let K := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have he : Function.Exact ((kernel.ι f).app D(i)) (f.app D(i)) :=
    exact_app_of_mono (ShortComplex.exact_of_f_is_kernel K (kernelIsKernel f)) _
  obtain ⟨y, rfl⟩ := (he x).mp hx
  have hy : y = 0 := hinj (by rw [kernel.condition, Hom.zero_app]; simp)
  rw [hy, map_zero]

end TauCeti.AlgebraicGeometry.projectiveLine
