/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # Sections of affine morphisms between spectra -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgHom

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Augmentations of an algebra correspond to sections of its spectrum. -/
def specSplitEpiEquiv : (A →ₐ[R] R) ≃ SplitEpi (Spec.algebraMap R A) :=
  Spec.homEquivAlgHom.symm.trans
    { toFun := fun p ↦ ⟨p.val, p.property.trans (Spec.algebraMap_self R)⟩
      invFun := fun s ↦ ⟨s.section_, s.id.trans (Spec.algebraMap_self R).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] theorem specSplitEpiEquiv_apply (f : A →ₐ[R] R) :
    specSplitEpiEquiv R A f = f.specSplitEpi := by
  apply SplitEpi.ext
  rw [specSplitEpiEquiv, Equiv.trans_apply, specSplitEpi_section]
  exact Spec.homEquivAlgHom_symm_apply_val f

@[simp] theorem specSplitEpiEquiv_symm_specSplitEpi (f : A →ₐ[R] R) :
    (specSplitEpiEquiv R A).symm f.specSplitEpi = f := by
  rw [← specSplitEpiEquiv_apply, Equiv.symm_apply_apply]

@[simp] theorem specSplitEpiEquiv_symm_apply_specSplitEpi (s : SplitEpi (Spec.algebraMap R A)) :
    ((specSplitEpiEquiv R A).symm s).specSplitEpi = s := by
  rw [← specSplitEpiEquiv_apply, Equiv.apply_symm_apply]

@[simp] theorem specSplitEpiEquiv_symm_apply_coe (s : SplitEpi (Spec.algebraMap R A)) :
    ((specSplitEpiEquiv R A).symm s : A →+* R) = (Spec.preimage s.section_).hom := by
  have h := specSplitEpiEquiv_symm_apply_specSplitEpi R A s
  rw [SplitEpi.ext_iff, specSplitEpi_section] at h
  rw [← h, Spec.preimage_map, CommRingCat.hom_ofHom]

@[simp] theorem specSplitEpiEquiv_symm_apply_apply (s : SplitEpi (Spec.algebraMap R A))
    (x : A) : (specSplitEpiEquiv R A).symm s x = (Spec.preimage s.section_).hom x :=
  DFunLike.congr_fun (specSplitEpiEquiv_symm_apply_coe R A s) x

end AlgHom
