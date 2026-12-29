/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.Equivalence

/-! # The two coordinates of the inverse on derived line representations -/

public noncomputable section

open CategoryTheory TauCeti ModuleCat

universe u v w w'

namespace DerivedCategory

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "D" => ObjectProperty.FullSubcategory (lineRepresentationProperty R A j)
local notation "E" => lineRepresentationEquiv R A j
local notation "H" => homologyFunctor (ModuleCat A) j

/-- The second coordinate of the inverse is the underlying line of
homology. This identification keeps track of all isomorphisms. -/
def lineRepresentationEquivInverseSndIso :
    (E).inverse ⋙ CategoryTheory.Prod.snd _ _ ⋙ (invertibleModules R).ι.core ≅
      (lineRepresentationProperty R A j).ι ⋙ (H).core ⋙ (F).core :=
  Functor.isoWhiskerLeft (E).inverse (lineRepresentationRestrictIso R A).symm ≪≫
    Functor.isoWhiskerRight (lineRepresentationEquivHomologyIso R A j) (F).core

@[simp] theorem lineRepresentationEquivInverseSndIso_hom_app_iso (K : D) :
    ((lineRepresentationEquivInverseSndIso R A j).hom.app K).iso =
      ((lineRepresentationRestrictIso R A).inv.app ((E).inverse.obj K)).iso ≪≫
        (F).mapIso ((lineRepresentationEquivHomologyIso R A j).hom.app K).iso := by rfl

@[simp] theorem lineRepresentationEquivInverseSndIso_inv_app_iso (K : D) :
    ((lineRepresentationEquivInverseSndIso R A j).inv.app K).iso =
      (F).mapIso ((lineRepresentationEquivHomologyIso R A j).inv.app K).iso ≪≫
        ((lineRepresentationRestrictIso R A).hom.app ((E).inverse.obj K)).iso := by rfl

/-- The surviving homology is invertible on restriction to the base. -/
theorem invertible_homology_of_lineRepresentationProperty (K : D) :
    Module.Invertible R ((F).obj ((H).obj K.obj.of)) :=
  (lineRepresentation_essImage_iff R A ⟨(H).obj K.obj.of⟩).mp
    ⟨(E).inverse.obj K, ⟨Core.isoMk ((lineRepresentationEquivHomologyIso R A j).hom.app K).iso⟩⟩

/-- The first coordinate is the action of the algebra on homology. -/
theorem lineRepresentationEquiv_inverse_fst (K : D) :
    ((E).inverse.obj K).1.as = lineCharacter R ((H).obj K.obj.of)
      (invertible_homology_of_lineRepresentationProperty R A j K) := by
  let p := (E).inverse.obj K
  let a := (eqToIso (lineRepresentation_obj_of R A p)).symm ≪≫
    ((lineRepresentationEquivHomologyIso R A j).hom.app K).iso
  have h := invertible_restrictScalars_character p.1.as p.2.of.obj
  exact (lineCharacter_restrictScalars R p.1.as p.2.of.obj h).symm.trans
    (lineCharacter_eq_of_iso R _ h _ a)

/-- The recovered character cuts out the full annihilator, including
the scheme structure when the coefficient algebra is commutative. -/
theorem lineRepresentationEquiv_inverse_ker (K : D) :
    RingHom.ker ((E).inverse.obj K).1.as.toRingHom =
      Module.annihilator A ((H).obj K.obj.of) := by
  rw [lineRepresentationEquiv_inverse_fst, ker_lineCharacter]

end DerivedCategory
