/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Objects in one degree with a prescribed property of their cohomology -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty (Core C)) (n : ℤ)

/-- The essential image in the derived groupoid of objects satisfying `P`
placed in degree `n`. -/
def singleCore : ObjectProperty (Core (DerivedCategory C)) :=
  (P.ι ⋙ (singleFunctor C n).core).essImage

theorem singleCore_def :
    P.singleCore n = (P.ι ⋙ (singleFunctor C n).core).essImage := by rfl

instance : (P.singleCore n).IsClosedUnderIsomorphisms := by
  rw [singleCore_def]
  infer_instance

/-- A presentation in degree `n` by an object of the original groupoid. -/
theorem singleCore_iff_exists (K : Core (DerivedCategory C)) :
    P.singleCore n K ↔ ∃ M : C, P (Core.mk M) ∧ Nonempty (K.of ≅ (singleFunctor C n).obj M) := by
  rw [singleCore_def]
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact ⟨M.obj.of, M.property, ⟨e.inv.iso⟩⟩
  · rintro ⟨M, hM, ⟨e⟩⟩
    exact ⟨⟨Core.mk M, hM⟩, ⟨Core.isoMk e.symm⟩⟩

instance (K : (P.singleCore n).FullSubcategory) : K.obj.of.IsGE n := by
  obtain ⟨_, _, ⟨e⟩⟩ := (P.singleCore_iff_exists n K.obj).mp K.property
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm n

instance (K : (P.singleCore n).FullSubcategory) : K.obj.of.IsLE n := by
  obtain ⟨_, _, ⟨e⟩⟩ := (P.singleCore_iff_exists n K.obj).mp K.property
  exact DerivedCategory.TStructure.t.isLE_of_iso e.symm n

variable [P.IsClosedUnderIsomorphisms]

/-- The intrinsic criterion does not require boundedness of the input. -/
theorem singleCore_iff (K : Core (DerivedCategory C)) :
    P.singleCore n K ↔ (∀ i : ℤ, i ≠ n → IsZero ((homologyFunctor C i).obj K.of)) ∧
      P ((homologyFunctor C n).core.obj K) := by
  let Q : ObjectProperty C := fun M ↦ P (Core.mk M)
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e h ↦ P.prop_of_iso (Core.isoMk e) h⟩
  rw [singleCore_iff_exists]
  exact exists_iso_singleFunctor_iff Q K.of n

@[simp] theorem singleCore_singleFunctor_obj_iff (M : Core C) :
    P.singleCore n ((singleFunctor C n).core.obj M) ↔ P M := by
  rw [singleCore_iff]
  refine (and_iff_right ?_).trans ?_
  · exact fun _ h ↦ isZero_homologyFunctor_obj_singleFunctor_obj M.of h
  exact P.prop_iff_of_iso (Core.isoMk ((singleFunctorCompHomologyFunctorIso C n).app M.of))

end CategoryTheory.ObjectProperty
