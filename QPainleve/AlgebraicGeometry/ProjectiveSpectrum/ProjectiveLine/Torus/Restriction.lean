/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Punctured
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.Algebra.Regular.SMul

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

open Polynomial

attribute [local instance] Scheme.algebraOfOver

/-- Each standard chart has a polynomial coordinate over the base ring,
with the chart origin cut out by the vanishing of the variable. -/
theorem exists_algEquiv_X_eq_affineCoordinate (i : Fin 2) :
    ∃ e : R[X] ≃ₐ[R] Γ(P, D(i)), e X = affineCoordinate R i := by
  let e : Γ(P, awayι R i ''ᵁ ⊤) ≃ₐ[R] R[X] :=
    AlgEquiv.ofCommutes (chartSectionsEquiv R i) fun x ↦ by
      rw [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp,
        RingHom.comp_apply]
      change chartSectionsEquiv R i ((P ↘ Spec (.of R)).appLE ⊤ _ le_top
        ((Scheme.ΓSpecIso (.of R)).inv x)) = _
      rw [chartSectionsEquiv_appLE]
      simp
  let a := (P).presheaf.mapIso (eqToIso (image_awayι_top R i)).op
  let b := AlgEquiv.ofCommutes (R := R) a.commRingCatIsoToRingEquiv
    (fun r ↦ Scheme.presheaf_map_algebraMap (eqToHom (image_awayι_top R i)) r)
  refine ⟨e.symm.trans b.symm, b.symm_apply_eq.mpr ?_⟩
  exact chartSectionsEquiv_symm_X_eq_affineCoordinate R i

/-- The affine coordinate is regular over any base ring. -/
theorem isRegular_affineCoordinate (i : Fin 2) : IsRegular (affineCoordinate R i) := by
  obtain ⟨e, he⟩ := exists_algEquiv_X_eq_affineCoordinate R i
  rw [← he, TauCeti.isRegular_map_iff]
  exact isRegular_X

/-- A map injective over the torus is a monomorphism if its source
has no coordinate torsion on either chart. -/
theorem mono_of_injective_app_inf {M N : (P).Modules}
    [M.IsQuasicoherent] (f : M ⟶ N) [(kernel f).IsQuasicoherent]
    (hr : ∀ i, IsSMulRegular Γ(M, D(i)) (affineCoordinate R i))
    (hf : Function.Injective (f.app (D(0) ⊓ D(1)))) : Mono f := by
  refine f.mono_of_forall_injective_app (isAffineOpen_basicOpen_coord R)
    (iSup_basicOpen_coord_eq_top R) fun i ↦ ?_
  have hD := isAffineOpen_basicOpen_coord R i
  apply f.injective_app_of_injective_app_basicOpen hD.isCompact
    (hr i)
  rwa [basicOpen_affineCoordinate, Proj.basicOpen_mul]

end TauCeti.AlgebraicGeometry.projectiveLine
