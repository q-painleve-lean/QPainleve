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

namespace CategoryTheory

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}

/-- A test section is the base change of a closed section exactly when
its projection annihilates the original ideal, including on nonreduced bases. -/
theorem IsPullback.ker_section_le_ker_iff_eq (H : IsPullback p q f g)
    (s : SplitEpi f) [IsClosedImmersion s.section_] (t : SplitEpi q) :
    s.section_.ker ≤ (t.section_ ≫ p).ker ↔ t = H.baseChangeSection s := by
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (H.isPullback_baseChangeSection s).flip inferInstance
  rw [← map_ker, le_map_iff_comap_le,
    ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback s.section_
      (H.isPullback_baseChangeSection s),
    Scheme.Hom.ker_le_ker_iff_of_comp_eq_id _ _ (H.baseChangeSection s).id t.id,
    SplitEpi.ext_iff, eq_comm]

namespace SplitEpi

variable (s t : SplitEpi f)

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
  rw [← map_bot g, le_map_iff_comap_le, t.map_sup_ker, ← comap_comp,
    ← H.baseChangeSection_fst t, ← le_map_iff_comap_le, map_bot, H.ker_section_le_ker_iff_eq,
    eq_comm]

end SplitEpi

end CategoryTheory
