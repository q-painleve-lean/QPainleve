/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Limits.Shapes.Pullback.Section
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! # Scheme-theoretic coincidence of two sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace CategoryTheory.SplitEpi

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (s t : SplitEpi f)

/-- Projecting the intersection with a closed section computes
the inverse image of the ideal on the section. -/
theorem map_sup_ker [IsClosedImmersion t.section_] (I : X.IdealSheafData) :
    (I ⊔ t.section_.ker).map f = I.comap t.section_ := by
  rw [← map_comap_of_isClosedImmersion, ← map_comp, t.id, map_id]

variable (H : IsPullback p q f g)

/-- Scheme-theoretic intersection of closed sections commutes with
arbitrary base change even after projection to the base. -/
theorem map_sup_ker_baseChange [IsClosedImmersion t.section_] (I : X.IdealSheafData) :
    (I.comap p ⊔ (H.baseChangeSection t).section_.ker).map q =
      ((I ⊔ t.section_.ker).map f).comap g := by
  have : IsClosedImmersion (H.baseChangeSection t).section_ :=
    MorphismProperty.of_isPullback (H.isPullback_baseChangeSection t).flip inferInstance
  rw [map_sup_ker, map_sup_ker, ← comap_comp, H.baseChangeSection_fst, comap_comp]

/-- The projected intersection ideal cuts out the equalizer of the sections
on all test schemes, including nonreduced ones. -/
theorem map_sup_ker_le_ker_iff [IsClosedImmersion s.section_] [IsClosedImmersion t.section_] :
    (s.section_.ker ⊔ t.section_.ker).map f ≤ g.ker ↔
      H.baseChangeSection s = H.baseChangeSection t := by
  have : IsClosedImmersion (H.baseChangeSection s).section_ :=
    MorphismProperty.of_isPullback (H.isPullback_baseChangeSection s).flip inferInstance
  rw [← map_bot g, le_map_iff_comap_le, ← t.map_sup_ker_baseChange H,
    (H.ker_eq_comap_of_comp_eq_id s.id (H.baseChangeSection s).id
      (H.baseChangeSection_fst s)).symm]
  have : IsClosedImmersion (H.baseChangeSection t).section_ :=
    MorphismProperty.of_isPullback (H.isPullback_baseChangeSection t).flip inferInstance
  rw [map_sup_ker, ← le_map_iff_comap_le, map_bot,
    Scheme.Hom.ker_le_ker_iff_of_comp_eq_id _ _ (H.baseChangeSection s).id
      (H.baseChangeSection t).id, SplitEpi.ext_iff]

end CategoryTheory.SplitEpi
