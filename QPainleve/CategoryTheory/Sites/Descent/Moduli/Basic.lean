/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-! # Descent of isomorphism classes in thin fibres -/

public section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

universe v' u'

variable {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [∀ a, Quiver.IsThin (F.obj a)] {U : C} {R : Presieve U}

/-- On thin fibres, isomorphisms comparing two choices of representatives
are automatically compatible on every overlap. -/
theorem isSeparatedFor_moduliFunctor_of_isThin (h : F.IsPrestackFor R) :
    Presieve.IsSeparatedFor F.moduliFunctor R := by
  intro x a b ha hb
  obtain ⟨A, rfl⟩ := F.moduliClass_surjective _ a
  obtain ⟨B, rfl⟩ := F.moduliClass_surjective _ b
  let T := F.toDescentData (fun i : R.category ↦ i.obj.hom)
  have e (i : R.category) : Nonempty ((T.obj A).obj i ≅ (T.obj B).obj i) := by
    have eq := (ha i.obj.hom i.property).trans (hb i.obj.hom i.property).symm
    rw [moduliFunctor_map_moduliClass, moduliFunctor_map_moduliClass] at eq
    exact F.moduliClass_eq_iff.mp eq
  exact F.moduliClass_eq_iff.mpr ⟨h.fullyFaithful.preimageIso
    (DescentData.isoMk (fun i ↦ (e i).some) (by intros; exact Subsingleton.elim _ _))⟩

/-- Thin fibres turn compatibility of local classes into descent data:
there is a unique transition on every overlap, so the cocycle holds. -/
theorem isSheafFor_moduliFunctor_of_isThin (h : F.IsStackFor R) :
    Presieve.IsSheafFor F.moduliFunctor R := by
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨F.isSeparatedFor_moduliFunctor_of_isThin h.isPrestackFor, fun x hx ↦ ?_⟩
  choose A hA using fun i : R.category ↦ F.moduliClass_surjective _ (x i.obj.hom i.property)
  let D : F.DescentData (fun i : R.category ↦ i.obj.hom) :=
    { obj := A
      hom := by
        intro Y q i j f g hf hg
        have e := hx f g i.property j.property (hf.trans hg.symm)
        rw [← hA i, ← hA j, moduliFunctor_map_moduliClass, moduliFunctor_map_moduliClass] at e
        exact (F.moduliClass_eq_iff.mp e).some.hom
      pullHom_hom := by intros; exact Subsingleton.elim _ _
      hom_self := by intros; exact Subsingleton.elim _ _
      hom_comp := by intros; exact Subsingleton.elim _ _ }
  rw [isStackFor_iff] at h
  obtain ⟨M, ⟨e⟩⟩ := h.essSurj.mem_essImage D
  refine ⟨F.moduliClass M, fun V f hf ↦ ?_⟩
  rw [moduliFunctor_map_moduliClass]
  exact (F.moduliClass_eq_iff.mpr ⟨DescentData.isoApp e (R.categoryMk f hf)⟩).trans
    (hA (R.categoryMk f hf))

/-- The presheaf of isomorphism classes of a thin stack is already a sheaf. -/
theorem isSheaf_moduliFunctor_of_isThin (J : GrothendieckTopology C) [F.IsStack J] :
    Presieve.IsSheaf J F.moduliFunctor :=
  fun _ _ hR ↦ F.isSheafFor_moduliFunctor_of_isThin (F.isStackFor' _ hR)

end CategoryTheory.Pseudofunctor
