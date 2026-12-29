/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Character.Basic
public import QPainleve.AlgebraicGeometry.Scheme.Augmentation

/-! # Graph lines in augmentation coordinates -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

local notation "π" => Spec.algebraMap R A
local notation "P" => Discrete (A →ₐ[R] R) × Core (InvertibleSheaf (Spec (CommRingCat.of R)))

/-- An affine graph line amounts to an augmentation and an invertible
sheaf on the base, without a choice of trivialization. -/
def affineGraphLineEquiv : P ≌ (π).graphLineProperty.FullSubcategory :=
  ((Discrete.equivalence (AlgHom.specSplitEpiEquiv R A)).prod
    CategoryTheory.Equivalence.refl).trans (π).graphLineEquiv

theorem affineGraphLineEquiv_def :
    affineGraphLineEquiv R A = ((Discrete.equivalence (AlgHom.specSplitEpiEquiv R A)).prod
      CategoryTheory.Equivalence.refl).trans (π).graphLineEquiv := by rfl

@[simp] theorem affineGraphLineEquiv_functor_obj (p : P) :
    (affineGraphLineEquiv R A).functor.obj p =
      (π).graphLineEquiv.functor.obj (⟨p.1.as.specSplitEpi⟩, p.2) := by
  rw [affineGraphLineEquiv_def]
  change (π).graphLineEquiv.functor.obj (⟨AlgHom.specSplitEpiEquiv R A p.1.as⟩, p.2) = _
  rw [AlgHom.specSplitEpiEquiv_apply]

/-- Morphisms in a fixed augmentation fiber are induced by the
isomorphisms of its lines. -/
@[simp] theorem affineGraphLineEquiv_functor_map (a : A →ₐ[R] R)
    {L M : Core (InvertibleSheaf (Spec (.of R)))} (i : L ⟶ M) :
    (affineGraphLineEquiv R A).functor.map (X := (Discrete.mk a, L))
        (Y := (Discrete.mk a, M)) (𝟙 _, i) =
      eqToHom (affineGraphLineEquiv_functor_obj R A (Discrete.mk a, L)) ≫
        (π).graphLineEquiv.functor.map (X := (Discrete.mk a.specSplitEpi, L))
          (Y := (Discrete.mk a.specSplitEpi, M)) (𝟙 _, i) ≫
        eqToHom (affineGraphLineEquiv_functor_obj R A (Discrete.mk a, M)).symm := by
  generalize_proofs _ h₁ h₂
  revert h₁ h₂
  rw [affineGraphLineEquiv_def, ← AlgHom.specSplitEpiEquiv_apply]
  intro h₁ h₂
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp] theorem affineGraphLineEquiv_inverse_obj_fst_coe
    (M : (π).graphLineProperty.FullSubcategory) :
    (((affineGraphLineEquiv R A).inverse.obj M).1.as : A →+* R) = (π).graphLineCharacter M := by
  rw [affineGraphLineEquiv_def, Scheme.Hom.graphLineCharacter_def]
  exact AlgHom.specSplitEpiEquiv_symm_apply_coe R A _

@[simp] theorem affineGraphLineEquiv_inverse_obj_fst_apply
    (M : (π).graphLineProperty.FullSubcategory) (x : A) :
    ((affineGraphLineEquiv R A).inverse.obj M).1.as x = (π).graphLineCharacter M x :=
  DFunLike.congr_fun (affineGraphLineEquiv_inverse_obj_fst_coe R A M) x

@[simp] theorem affineGraphLineEquiv_inverse_obj_snd
    (M : (π).graphLineProperty.FullSubcategory) :
    ((affineGraphLineEquiv R A).inverse.obj M).2 = ((π).graphLineEquiv.inverse.obj M).2 := by
  rw [affineGraphLineEquiv_def]
  rfl

@[simp] theorem affineGraphLineEquiv_inverse_map_snd
    {M N : (π).graphLineProperty.FullSubcategory} (i : M ⟶ N) :
    ((affineGraphLineEquiv R A).inverse.map i).2 =
      eqToHom (affineGraphLineEquiv_inverse_obj_snd R A M) ≫
        ((π).graphLineEquiv.inverse.map i).2 ≫
      eqToHom (affineGraphLineEquiv_inverse_obj_snd R A N).symm := by
  generalize_proofs _ h₁ h₂
  revert h₁ h₂
  rw [affineGraphLineEquiv_def]
  intro h₁ h₂
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end TauCeti.AlgebraicGeometry
