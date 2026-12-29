/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Preserves
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import TauCeti.Algebra.Category.ModuleCat.AB

/-! # Inverting an endomorphism on a homological complex term by term -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [HasZeroMorphisms C] [Ring R]
    {F : C ⥤ ModuleCat.{u} R} [F.PreservesZeroMorphisms] (τ : F ⟶ F)
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- The iterate system on the image of a complex, with its degreewise localization. -/
def iterateColimitComplexCocone :
    Cocone (Functor.ofSequence (X := fun _ ↦ (F.mapHomologicalComplex c).obj K)
      fun _ ↦ (τ.mapHomologicalComplex c).app K) where
  pt := (τ.iterateColimit.mapHomologicalComplex c).obj K
  ι := .ofSequence (fun n ↦ ((τ.iterateColimitι n).mapHomologicalComplex c).app K) (by
    intro n
    simp only [Functor.ofSequence_map_homOfLE_succ]
    apply HomologicalComplex.hom_ext
    intro i
    exact congr_app (τ.comp_iterateColimitι_succ n) (K.X i))

@[simp] theorem iterateColimitComplexCocone_pt :
    (τ.iterateColimitComplexCocone K).pt = (τ.iterateColimit.mapHomologicalComplex c).obj K :=
  (rfl)

@[reassoc (attr := simp)] theorem iterateColimitComplexCocone_ι_app (n : ℕ) :
    (τ.iterateColimitComplexCocone K).ι.app n ≫ eqToHom (τ.iterateColimitComplexCocone_pt K) =
      ((τ.iterateColimitι n).mapHomologicalComplex c).app K := by
  exact Category.comp_id _

/-- The cocone of iterates is colimiting in complexes, before localization
at quasi-isomorphisms. -/
def isColimitIterateColimitComplexCocone : IsColimit (τ.iterateColimitComplexCocone K) :=
  HomologicalComplex.isColimitOfEval _ _ fun i ↦ by
    let E := (evaluation C (ModuleCat R)).obj (K.X i)
    let D := Functor.ofSequence (X := fun _ ↦ (F.mapHomologicalComplex c).obj K)
      fun _ ↦ (τ.mapHomologicalComplex c).app K
    let e : (Functor.ofSequence (X := fun _ ↦ F) fun _ ↦ τ) ⋙ E ⟶
        D ⋙ HomologicalComplex.eval _ _ i :=
      .ofSequence (fun _ ↦ 𝟙 _) (by
        intro n
        simp only [Functor.comp_map, D, Functor.ofSequence_map_homOfLE_succ,
          Category.id_comp, Category.comp_id]
        rfl)
    have h := isColimitOfPreserves E τ.isColimitIterateColimitCocone
    let a : (Functor.ofSequence (X := fun _ ↦ F) fun _ ↦ τ) ⋙ E ≅
        D ⋙ HomologicalComplex.eval _ _ i :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ e.naturality f)
    apply (IsColimit.precomposeHomEquiv a _).toFun
    let b := E.mapIso (eqToIso τ.iterateColimitCocone_pt)
    refine IsColimit.ofIsoColimit h (Cocone.ext b fun n ↦ ?_)
    exact (congr_app (τ.iterateColimitCocone_ι_app n) (K.X i)).trans (Category.id_comp _).symm

end CategoryTheory.NatTrans
