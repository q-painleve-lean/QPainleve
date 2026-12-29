/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Grp.AB

/-! # Limits and colimits of functors with an endomorphism inverted

The iterate colimit is the sequential colimit of the repeated endomorphism.
Each stage preserves the given cone or cocone, and filtered colimits of modules
commute with finite limits.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R]
    {F : C ⥤ ModuleCat.{u} R} (τ : F ⟶ F)

/-- The sequential cocone whose legs are the canonical maps from each stage. -/
def iterateColimitCocone : Cocone (Functor.ofSequence (X := fun _ ↦ F) fun _ ↦ τ) where
  pt := τ.iterateColimit
  ι := .ofSequence (fun n ↦ τ.iterateColimitι n) (by intro n; simp)

@[simp] theorem iterateColimitCocone_pt :
    τ.iterateColimitCocone.pt = τ.iterateColimit := (rfl)

@[reassoc (attr := simp)] theorem iterateColimitCocone_ι_app (n : ℕ) :
    τ.iterateColimitCocone.ι.app n ≫ eqToHom τ.iterateColimitCocone_pt =
      τ.iterateColimitι n := by
  change τ.iterateColimitι n ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The pointwise iterate colimit realizes the sequential colimit in the functor category. -/
def isColimitIterateColimitCocone : IsColimit τ.iterateColimitCocone where
  desc s := τ.iterateColimitDesc (fun n ↦ s.ι.app n) (by
    intro n
    simpa using s.w (homOfLE (n.le_add_right 1)))
  fac s n := τ.iterateColimitι_iterateColimitDesc _ _ n
  uniq s m h := by
    apply τ.iterateColimit_hom_ext
    intro n
    rw [iterateColimitι_iterateColimitDesc]
    exact h n

private def iterateColimitIso :
    (Functor.ofSequence (X := fun _ ↦ F) fun _ ↦ τ).flip ⋙ colim ≅ τ.iterateColimit :=
  (colimitFlipIsoCompColim _).symm ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso τ.isColimitIterateColimitCocone

instance {J : Type*} [SmallCategory J] [FinCategory J] (K : J ⥤ C) [PreservesLimit K F] :
    PreservesLimit K τ.iterateColimit := by
  have : HasExactColimitsOfShape ℕ (ModuleCat.{u} R) :=
    HasExactColimitsOfShape.domain_of_functor ℕ (forget₂ (ModuleCat R) AddCommGrpCat)
  have : PreservesLimit K (Functor.ofSequence (X := fun _ ↦ F) fun _ ↦ τ).flip :=
    preservesLimit_of_evaluation _ _ fun _ ↦ inferInstanceAs (PreservesLimit K F)
  exact preservesLimit_of_natIso K τ.iterateColimitIso

instance {J : Type*} [Category* J] (K : J ⥤ C) [PreservesColimit K F] :
    PreservesColimit K τ.iterateColimit := by
  have : PreservesColimit K (Functor.ofSequence (X := fun _ ↦ F) fun _ ↦ τ).flip :=
    preservesColimit_of_evaluation _ _ fun _ ↦ inferInstanceAs (PreservesColimit K F)
  exact preservesColimit_of_natIso K τ.iterateColimitIso

instance (J : Type*) [SmallCategory J] [FinCategory J] [PreservesLimitsOfShape J F] :
    PreservesLimitsOfShape J τ.iterateColimit where

instance (J : Type*) [Category* J] [PreservesColimitsOfShape J F] :
    PreservesColimitsOfShape J τ.iterateColimit where

instance [PreservesFiniteLimits F] : PreservesFiniteLimits τ.iterateColimit where
  preservesFiniteLimits _ := inferInstance

instance [PreservesFiniteColimits F] : PreservesFiniteColimits τ.iterateColimit where
  preservesFiniteColimits _ := inferInstance

instance [HasZeroMorphisms C] [F.PreservesZeroMorphisms] [F.PreservesHomology] :
    τ.iterateColimit.PreservesHomology where
  preservesKernels _ _ f := by
    have := Functor.PreservesHomology.preservesKernel F f
    infer_instance
  preservesCokernels _ _ f := by
    have := Functor.PreservesHomology.preservesCokernel F f
    infer_instance

end CategoryTheory.NatTrans
