/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! # A finite presentation for simultaneous lifting -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}

/-- A finite interval leading to an epic diagonal gives a presentation
of the obstruction even when the principal parts are of infinite type. -/
theorem isFinitePresentation_cokernel_quotientDiagonal_of_le [Finite I]
    {U V : I → Subobject M}
    (h : U ≤ V) [Epi (quotientDiagonal V)]
    (hV : ((⨅ i, V i : Subobject M) : Y.Modules).IsFiniteType)
    (hQ : (∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i))).IsFinitePresentation) :
    (cokernel (quotientDiagonal U)).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
    (intervalRestrictionCokernelIso h) (isFinitePresentation_cokernel _)

end AlgebraicGeometry.Scheme.Modules
