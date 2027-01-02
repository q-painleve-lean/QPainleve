/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Morphisms on an affine open in the original section modules

Evaluate maps of pullbacks along the open immersion on sections over the
open itself.
Only the restriction of the source to this open has to be quasicoherent.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {U : X.Opens}

local notation "pb" => pullback U.ι
local notation "res(" E ")" => U.ι.pullbackSectionsLE E U ⊤ U.ι_preimage_self.ge

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Linear maps of sections over an affine open, as maps of sheaves on the open. -/
def affineOpenHomEquiv (hU : IsAffineOpen U) (M N : X.Modules) [((pb).obj M).IsQuasicoherent] :
    ((pb).obj M ⟶ (pb).obj N) ≃ (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) := by
  letI : IsAffine U.toScheme := hU
  exact (((pb).obj M).affineSectionsHomEquiv ((pb).obj N)).trans
    (LinearEquiv.arrowCongrAddEquiv (pullbackSectionsEquiv U M).symm
      (pullbackSectionsEquiv U N).symm).toEquiv

variable (hU : IsAffineOpen U) {M N P : X.Modules}

@[simp] theorem pullbackSectionsLE_affineOpenHomEquiv
    [((pb).obj M).IsQuasicoherent] (f : (pb).obj M ⟶ (pb).obj N)
    (s : Γ(M, U)) :
    res(N) (affineOpenHomEquiv hU M N f s) = f.app ⊤ (res(M) s) := by
  let : IsAffine U.toScheme := hU
  rw [← pullbackSectionsEquiv_apply]
  change pullbackSectionsEquiv U N ((pullbackSectionsEquiv U N).symm
    ((((pb).obj M).affineSectionsHomEquiv ((pb).obj N) f) (pullbackSectionsEquiv U M s))) = _
  rw [LinearEquiv.apply_symm_apply, affineSectionsHomEquiv_apply]
  rw [pullbackSectionsEquiv_apply]
  exact sectionsFunctor_map_hom_apply ⊤ f (res(M) s)

@[simp] theorem app_affineOpenHomEquiv_symm
    [((pb).obj M).IsQuasicoherent] (f : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U))
    (s : Γ(M, U)) :
    ((affineOpenHomEquiv hU M N).symm f).app ⊤ (res(M) s) = res(N) (f s) := by
  rw [← pullbackSectionsLE_affineOpenHomEquiv hU, Equiv.apply_symm_apply]

@[simp] theorem affineOpenHomEquiv_map
    [((pb).obj M).IsQuasicoherent] (f : M ⟶ N) :
    affineOpenHomEquiv hU M N ((pb).map f) = f.appₗ U := by
  ext s
  apply (N.bijective_pullbackSectionsLE_ι U ⊤ rfl).injective
  rw [pullbackSectionsLE_affineOpenHomEquiv, Scheme.Hom.pullbackSectionsLE_naturality,
    Hom.appₗ_apply]

@[simp] theorem affineOpenHomEquiv_id (M : X.Modules) [((pb).obj M).IsQuasicoherent] :
    affineOpenHomEquiv hU M M (𝟙 ((pb).obj M)) = LinearMap.id := by
  rw [← (pb).map_id, affineOpenHomEquiv_map]
  ext
  simp

@[simp] theorem affineOpenHomEquiv_comp
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (f : (pb).obj M ⟶ (pb).obj N) (g : (pb).obj N ⟶ (pb).obj P) :
    affineOpenHomEquiv hU M P (f ≫ g) =
      (affineOpenHomEquiv hU N P g).comp (affineOpenHomEquiv hU M N f) := by
  ext s
  apply (P.bijective_pullbackSectionsLE_ι U ⊤ rfl).injective
  rw [LinearMap.comp_apply, pullbackSectionsLE_affineOpenHomEquiv,
    pullbackSectionsLE_affineOpenHomEquiv, pullbackSectionsLE_affineOpenHomEquiv]
  rfl

/-- An isomorphism of sections gives an isomorphism on the affine open. -/
def isoOfAffineOpenSections
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)) :
    (pb).obj M ≅ (pb).obj N where
  hom := (affineOpenHomEquiv hU M N).symm e.toLinearMap
  inv := (affineOpenHomEquiv hU N M).symm e.symm.toLinearMap
  hom_inv_id := by
    apply (affineOpenHomEquiv hU M M).injective
    simp
  inv_hom_id := by
    apply (affineOpenHomEquiv hU N N).injective
    simp

@[simp] theorem isoOfAffineOpenSections_hom
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)) :
    (isoOfAffineOpenSections hU e).hom = (affineOpenHomEquiv hU M N).symm e.toLinearMap := by rfl

@[simp] theorem isoOfAffineOpenSections_inv
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)) :
    (isoOfAffineOpenSections hU e).inv = (affineOpenHomEquiv hU N M).symm e.symm.toLinearMap := by
  rfl

section Iso

variable (M N)

/-- Isomorphisms on the affine open are equivalent to linear equivalences
of sections there. Both directions use the original section modules. -/
def affineOpenIsoEquiv (hU : IsAffineOpen U) (M N : X.Modules)
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent] :
    ((pb).obj M ≅ (pb).obj N) ≃ (Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)) where
  toFun e := LinearEquiv.ofLinearMap (affineOpenHomEquiv hU M N e.hom)
    (affineOpenHomEquiv hU N M e.inv)
    (by rw [← affineOpenHomEquiv_comp, e.inv_hom_id, affineOpenHomEquiv_id])
    (by rw [← affineOpenHomEquiv_comp, e.hom_inv_id, affineOpenHomEquiv_id])
  invFun := isoOfAffineOpenSections hU
  left_inv e := Iso.ext ((affineOpenHomEquiv hU M N).symm_apply_apply e.hom)
  right_inv e := LinearEquiv.toLinearMap_injective
    ((affineOpenHomEquiv hU M N).apply_symm_apply e.toLinearMap)

@[simp] theorem affineOpenIsoEquiv_toLinearMap
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (e : (pb).obj M ≅ (pb).obj N) :
    (affineOpenIsoEquiv hU M N e).toLinearMap = affineOpenHomEquiv hU M N e.hom := by rfl

@[simp] theorem affineOpenIsoEquiv_symm
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (e : (pb).obj M ≅ (pb).obj N) :
    (affineOpenIsoEquiv hU M N e).symm = affineOpenIsoEquiv hU N M e.symm := by rfl

@[simp] theorem affineOpenIsoEquiv_symm_apply
    [((pb).obj M).IsQuasicoherent] [((pb).obj N).IsQuasicoherent]
    (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)) :
    (affineOpenIsoEquiv hU M N).symm e = isoOfAffineOpenSections hU e := by rfl

end Iso

end AlgebraicGeometry.Scheme.Modules
