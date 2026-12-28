/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Subobject.Image

/-!
# Images of subobjects under functors
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- Compute the image of the mapped inclusion using its original representative. -/
@[simp] theorem imageSubobject_map_mk_arrow [HasImages D] [HasEqualizers D]
    {A M : C} (m : A ⟶ M) [Mono m] :
    imageSubobject (F.map (Subobject.mk m).arrow) = imageSubobject (F.map m) := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Functor.map_comp, imageSubobject_iso_comp]

/-- Taking the image of the mapped inclusion is monotone, even if the functor
does not preserve monomorphisms. -/
theorem monotone_imageSubobject_map_arrow [HasImages D] (M : C) :
    Monotone (fun W : Subobject M ↦ imageSubobject (F.map W.arrow)) := by
  intro A B h
  change imageSubobject (F.map A.arrow) ≤ imageSubobject (F.map B.arrow)
  rw [← Subobject.ofLE_arrow h, Functor.map_comp]
  exact imageSubobject_comp_le _ _

/-- Mapping an image inclusion gives the image of the mapped morphism when
the functor sends the factor through the image to an epimorphism. -/
@[simp high]
theorem imageSubobject_map_imageSubobject_arrow [Balanced D] [HasImages D] [HasEqualizers D]
    {M N : C} (g : M ⟶ N) [HasImage g] [Epi (F.map (factorThruImageSubobject g))] :
    imageSubobject (F.map (imageSubobject g).arrow) = imageSubobject (F.map g) := by
  conv_rhs => rw [← imageSubobject_arrow_comp g, Functor.map_comp, imageSubobject_comp_eq_of_epi]

end CategoryTheory.Functor
