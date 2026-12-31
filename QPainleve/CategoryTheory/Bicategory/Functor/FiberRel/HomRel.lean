/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Adjunction.Precomp
public import QPainleve.CategoryTheory.Bicategory.Functor.FiberRel.Basic
import TauCeti.CategoryTheory.Functor.Basic

/-! # Factoring a full essentially surjective transformation by its fibre relations -/

public noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Category* B] {F G D : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    (η : F ⟶ G)

/-- Identify exactly the arrows with the same image in each component.
Naturality of the comparison isomorphisms gives stability under transitions. -/
def homRel : F.FiberRel where
  rel i := (η.app i).toFunctor.homRel
  map {i j} f {X Y a b} h := by
    exact (Functor.map_eq_map_iff_of_iso (Cat.Hom.toNatIso (η.naturality f))
      (f := a) (g := b)).mpr (congrArg (G.map f).toFunctor.map h)

@[simp] theorem homRel_rel (i : LocallyDiscrete B) :
    η.homRel.rel i = (η.app i).toFunctor.homRel := by rfl

instance (i : LocallyDiscrete B) : Congruence (η.homRel.rel i) := by
  rw [homRel_rel]
  infer_instance

theorem respects_homRel : η.homRel.Respects η :=
  (η.homRel.respects_iff η).mpr fun i _ _ a b h ↦ by rwa [homRel_rel, Functor.homRel_iff] at h

/-- The transformation induced on the quotient by equality of images. -/
abbrev homRelLift : η.homRel.quotient ⟶ G := η.homRel.lift η η.respects_homRel

instance (i : LocallyDiscrete B) [(η.app i).toFunctor.Full] [(η.app i).toFunctor.EssSurj] :
    (η.homRelLift.app i).toFunctor.IsEquivalence := by
  rw [homRelLift, FiberRel.lift_app_toFunctor]
  generalize η.homRel.quotient_obj i = e
  generalize η.homRel.quotient.obj i = C at e ⊢
  subst C
  erw [eqToHom_refl]
  exact inferInstanceAs (Quotient.lift (η.app i).toFunctor.homRel (η.app i).toFunctor
    (by simp)).IsEquivalence

/-- Any transformation factoring up to isomorphism through `η` respects
its kernel relation. This direction requires no fullness or surjectivity. -/
theorem respects_homRel_of_mem_essImage_precomp {θ : F ⟶ D}
    (h : (precomp D η).essImage θ) : η.homRel.Respects θ := by
  obtain ⟨ψ, ⟨e⟩⟩ := h
  apply (η.homRel.mem_essImage_precomp_iff θ).mp
  refine ⟨η.homRelLift ≫ ψ, ⟨(Bicategory.associator _ _ _).symm ≪≫ ?_⟩⟩
  rw [homRelLift, FiberRel.projection_lift]
  exact e

variable [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.EssSurj]

private theorem isEquivalence_precomp_homRelLift :
    (precomp D η.homRelLift).IsEquivalence :=
  (equivalenceOfIsEquivalence η.homRelLift).isEquivalence_precomp_hom D

private def precompIso :
    precomp D η ≅ precomp D η.homRelLift ⋙ precomp D η.homRel.projection :=
  eqToIso (congrArg (precomp D) (η.homRel.projection_lift η η.respects_homRel).symm) ≪≫
    associatorNatIsoRight _ _ D

/-- Precomposition is fully faithful on modifications, even if the transformation
identifies arrows in the fibres. -/
def fullyFaithfulPrecomp (D : LocallyDiscrete B ⥤ᵖ Cat.{v, u}) :
    (precomp D η).FullyFaithful := by
  letI := η.isEquivalence_precomp_homRelLift (D := D)
  exact (Functor.FullyFaithful.ofFullyFaithful _).ofIso (η.precompIso (D := D)).symm

/-- A transformation factors up to isomorphism precisely when it identifies
every pair of arrows identified by the given transformation. -/
theorem mem_essImage_precomp_iff (θ : F ⟶ D) :
    (precomp D η).essImage θ ↔ η.homRel.Respects θ := by
  let := η.isEquivalence_precomp_homRelLift (D := D)
  rw [Functor.essImage_eq_of_natIso η.precompIso, Functor.essImage_comp_of_essSurj,
    FiberRel.mem_essImage_precomp_iff]

end CategoryTheory.Pseudofunctor.StrongTrans
