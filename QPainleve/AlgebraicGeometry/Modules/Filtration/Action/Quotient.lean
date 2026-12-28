/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Invertible
public import QPainleve.CategoryTheory.Subobject.Quotient.Functor
public import QPainleve.CategoryTheory.Abelian.SubquotientPresentation

/-! # The action of an invertible homogeneous family on intervals -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

namespace Filtration.Action

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A) (j : L ⟶ A)

open TauCeti.SubquotientPresentation

/-- The action factors through the translated stage. -/
theorem factors_weightAction {V V' : Subobject W.X} (hv : actionImage W j V = V') :
    V'.Factors (L ◁ V.arrow ≫ weightAction W j) :=
  (imageSubobject_le_iff_factors _ _).mp ((actionImage_eq_imageSubobject W j V).symm.trans hv).le

variable [SheafOfModules.isInvertible Y L] [IsIso (weightAction W j)]
    {U V U' V' : Subobject W.X} (h : U ≤ V) (h' : U' ≤ V')
    (hu : actionImage W j U = U') (hv : actionImage W j V = V')

/-- The quotient between two translated subobjects is the old quotient
tensored by the weight line. The identifications of the two ends are
parameters, so the target can be given in the original filtration. -/
def actionIntervalIso :
    L ⊗ cokernel (ofLE U V h) ≅ cokernel (ofLE U' V' h') :=
  (tensorLeft L).mapCokernelOfLEIso h ≪≫
    (quotient _ _ ((tensorLeft L).subobjectMk_map_arrow_le h)).isoInduced
      (quotient _ _ h') (asIso (weightAction W j))
      ((actionImage_eq_mapIso W j V).symm.trans hv)
      ((actionImage_eq_mapIso W j U).symm.trans hu)

/-- The comparison on quotient projections is induced by the
homogeneous action restricted to the upper endpoint. -/
@[reassoc (attr := simp)] theorem whiskerLeft_π_actionIntervalIso_hom :
    L ◁ cokernel.π (ofLE U V h) ≫ (actionIntervalIso W j h h' hu hv).hom =
      V'.factorThru _ (factors_weightAction W j hv) ≫ cokernel.π (ofLE U' V' h') := by
  obtain ⟨g, hg, hπ⟩ := mapsTo_iff.mp
    (mapsTo_isoInduced (quotient _ _ ((tensorLeft L).subobjectMk_map_arrow_le h))
      (quotient _ _ h') (asIso (weightAction W j))
      ((actionImage_eq_mapIso W j V).symm.trans hv)
      ((actionImage_eq_mapIso W j U).symm.trans hu))
  rw [actionIntervalIso, Iso.trans_hom]
  change (tensorLeft L).map _ ≫ _ ≫ _ = _
  rw [Functor.map_π_mapCokernelOfLEIso_hom_assoc]
  rw [π_quotient, π_quotient] at hπ
  erw [← hπ, ← Category.assoc]
  congr 1
  apply (cancel_mono V'.arrow).mp
  erw [Category.assoc, hg, Subobject.factorThru_arrow]
  exact underlyingIso_arrow_assoc ((tensorLeft L).map V.arrow) (weightAction W j)

end Filtration.Action

end AlgebraicGeometry.Scheme.Modules
