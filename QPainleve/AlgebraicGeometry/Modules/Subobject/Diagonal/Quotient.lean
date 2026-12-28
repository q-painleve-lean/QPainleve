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
    (hu : pulled g (⨅ i, U i : Subobject M) = ⨅ i, pulled g (U i))
    (hv : pulled g (⨅ i, V i : Subobject M) = ⨅ i, pulled g (V i))
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))

local notation "incl" =>
  ((fun i ↦ pulled_mono g (h i)) : (fun i ↦ pulled g (U i)) ≤ (fun i ↦ pulled g (V i)))

/-- Naturality of the source of the interval computation. -/
@[reassoc]
theorem map_ofLE_pulledInfIso_hom
    (hn : Mono ((pullback g).map (⨅ i, U i : Subobject M).arrow)) :
    (pullback g).map (ofLE _ _ (iInf_mono h)) ≫ (pulledInfIso g hv hm).hom =
      (pulledInfIso g hu hn).hom ≫ ofLE _ _ (iInf_mono (incl)) := by
  rw [← cancel_mono (⨅ i, pulled g (V i) : Subobject _).arrow, Category.assoc,
    pulledInfIso_hom_arrow, ← Functor.map_comp, ofLE_arrow, Category.assoc,
    ofLE_arrow, pulledInfIso_hom_arrow]

/-- Pullback of a quotient of intersections. Only the larger intersection
needs to inject into the ambient sheaf after pullback. -/
def pulledIntersectionQuotientIso :
    (pullback g).obj (cokernel (ofLE _ _ (iInf_mono h))) ≅
      cokernel (ofLE _ _ (iInf_mono (incl))) :=
  pulledCokernelIso g (iInf_mono h) hm ≪≫
    cokernel.mapIso _ _ (Subobject.isoOfEq _ _ hu) (Subobject.isoOfEq _ _ hv)
      (by simp [Subobject.isoOfEq])

@[reassoc (attr := simp)]
theorem map_π_pulledIntersectionQuotientIso_hom :
    (pullback g).map (cokernel.π (ofLE _ _ (iInf_mono h))) ≫
        (pulledIntersectionQuotientIso g h hu hv hm).hom =
      (pulledInfIso g hv hm).hom ≫ cokernel.π (ofLE _ _ (iInf_mono (incl))) := by
  have e : (pulledInfIso g hv hm).hom =
      (pulledIso g _ hm).hom ≫ (Subobject.isoOfEq _ _ hv).hom := by
    rw [← cancel_mono (⨅ i, pulled g (V i) : Subobject _).arrow]
    simp [Subobject.isoOfEq]
  simp [pulledIntersectionQuotientIso, e, cokernel.mapIso]

/-- The diagonal identification of the quotient of intersections with
the product of the interval quotients commutes with base change. -/
@[reassoc]
theorem map_quotientIntersectionIso_hom [Finite I] [Epi (quotientDiagonal U)]
    (ht : ∀ i, Mono ((pullback g).map (V i).arrow)) :
    letI := epi_quotientDiagonal_pulled U g
    (pullback g).map (quotientIntersectionIso h).hom ≫ (pulledIntervalProductIso g h ht).hom =
      (pulledIntersectionQuotientIso g h hu hv hm).hom ≫
        (quotientIntersectionIso (incl)).hom := by
  have := epi_quotientDiagonal_pulled U g
  rw [← cancel_epi ((pullback g).map (cokernel.π (ofLE _ _ (iInf_mono h)))),
    ← Category.assoc, ← Functor.map_comp, π_quotientIntersectionIso_hom,
    map_intervalRestriction g hv hm h ht, map_π_pulledIntersectionQuotientIso_hom_assoc,
    π_quotientIntersectionIso_hom]

end AlgebraicGeometry.Scheme.Modules
