/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators

/-! # Testing the cone of a map on a shifted family -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- The cone is orthogonal to the thick envelope of a family if and only if the
map induces bijections on morphisms out of each shift of the family. -/
theorem rightOrthogonal_triangEnvelope_ofObj_obj₃_iff {ι : Type*} (B : ι → C)
    {T : Triangle C} (hT : T ∈ distTriang C) :
    (ofObj B).triangEnvelope.rightOrthogonal T.obj₃ ↔
      ∀ i (n : ℤ), Function.Bijective (fun g : (B i)⟦n⟧ ⟶ T.obj₁ ↦ g ≫ T.mor₁) := by
  rw [rightOrthogonal_triangEnvelope, rightOrthogonal_obj₃_iff_isColocal _ hT]
  constructor
  · intro h i n
    exact h _ ⟨_, n, Iso.refl _, ofObj_apply B i⟩
  · rintro h Y ⟨_, n, e, ⟨i⟩⟩
    exact (MorphismProperty.isColocal_single_iff_bijective T.mor₁ Y).mp
      ((MorphismProperty.single T.mor₁).isColocal.prop_of_iso e.symm
        ((MorphismProperty.isColocal_single_iff_bijective T.mor₁ _).mpr (h i n)))

end CategoryTheory.ObjectProperty
