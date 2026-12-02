/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Modification

/-!
# Blowups that are modifications

A blowup with nowhere dense center on a locally Noetherian scheme is a modification.
Every affine ideal is finitely generated, so the general blowup modification criterion applies.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme, the blowup of a center with dense complement is a
modification. -/
theorem isModification_blowupToBase_of_dense_compl [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : Dense (I.support.compl : Set X)) : IsModification I.blowupToBase :=
  I.isModification_blowupToBase (fun U ↦ by
    let := IsLocallyNoetherian.component_noetherian U
    exact (I.ideal U).fg_of_isNoetherianRing)
    (interior_eq_empty_iff_dense_compl.mpr hI)

end AlgebraicGeometry.Scheme.IdealSheafData
