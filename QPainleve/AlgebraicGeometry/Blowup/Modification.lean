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
Tau Ceti supplies the modification witness on the complement of the center.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme, the blowup of a center with dense complement is a
modification. -/
theorem isModification_blowupToBase_of_dense_compl [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : Dense (I.support.compl : Set X)) : IsModification I.blowupToBase := by
  exact IsModification.of_witness _ (witness_blowupToBase
    (interior_eq_empty_iff_dense_compl.mpr hI))

end AlgebraicGeometry.Scheme.IdealSheafData
