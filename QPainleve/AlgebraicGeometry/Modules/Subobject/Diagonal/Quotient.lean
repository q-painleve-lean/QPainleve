/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Basic

/-! # Universal identification of a quotient of intersections -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Subobject hiding pullback
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} (g : T ⟶ Y)

variable {I : Type*} {U V : I → Subobject M} (h : U ≤ V)
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))

local notation "incl" =>
  ((fun i ↦ pulled_mono g (h i)) : (fun i ↦ pulled g (U i)) ≤ (fun i ↦ pulled g (V i)))

/-- The diagonal identification of the quotient of intersections with
the product of the interval quotients commutes with base change. -/
@[reassoc]
theorem map_quotientIntersectionIso_hom [Finite I] [Epi (quotientDiagonal U)]
    (ht : ∀ i, Mono ((pullback g).map (V i).arrow)) :
    letI _epiV := epi_quotientDiagonal_of_le h
    letI _epiU := epi_quotientDiagonal_pulled U g
    (pullback g).map (quotientIntersectionIso h).hom ≫ (pulledIntervalProductIso g h ht).hom =
      (pulledIntersectionQuotientIso g h (pulled_iInf_of_epi_quotientDiagonal U g)
          (pulled_iInf_of_epi_quotientDiagonal V g) hm).hom ≫
        (quotientIntersectionIso (incl)).hom := by
  have epiV := epi_quotientDiagonal_of_le h
  have epiU := epi_quotientDiagonal_pulled U g
  rw [← cancel_epi ((pullback g).map (cokernel.π (ofLE _ _ (iInf_mono h)))),
    ← Category.assoc, ← Functor.map_comp, π_quotientIntersectionIso_hom,
    map_intervalRestriction g (pulled_iInf_of_epi_quotientDiagonal V g) hm h ht,
    map_π_pulledIntersectionQuotientIso_hom_assoc,
    π_quotientIntersectionIso_hom]

end AlgebraicGeometry.Scheme.Modules
