/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! # The graph ideal as a test for a prescribed section

The test is on the original scheme: the composite of the proposed
section with the projection must annihilate the original ideal. This
retains information even on test schemes supported at a single point.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) (M : f.graphLineProperty.FullSubcategory)

include H

/-- The ideal test compares sections on the scheme itself. The test
section does not have to be closed. -/
theorem graphLineIdeal_le_ker_iff_eq (s : SplitEpi f) [IsClosedImmersion s.section_]
    (hs : f.graphLineIdeal M = s.section_.ker) (t : SplitEpi q) :
    f.graphLineIdeal M ≤ (t.section_ ≫ p).ker ↔ t = H.baseChangeSection s := by
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (H.isPullback_baseChangeSection s).flip inferInstance
  rw [← map_bot, map_comp, le_map_iff_comap_le, map_bot, hs,
    ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback s.section_
      (H.isPullback_baseChangeSection s),
    Scheme.Hom.ker_le_ker_iff_of_comp_eq_id _ _ (H.baseChangeSection s).id t.id,
    SplitEpi.ext_iff, eq_comm]

/-- After any change of base the original graph ideal picks out one
section, without a separatedness hypothesis on the ambient morphism. -/
theorem existsUnique_section_graphLineIdeal :
    ∃! t : SplitEpi q, f.graphLineIdeal M ≤ (t.section_ ≫ p).ker := by
  obtain ⟨s, hs, he⟩ := f.exists_closed_section_graphLineIdeal M
  exact ⟨H.baseChangeSection s, (H.graphLineIdeal_le_ker_iff_eq M s he _).mpr rfl,
    fun t ht ↦ (H.graphLineIdeal_le_ker_iff_eq M s he t).mp ht⟩

/-- For an affine section, the ideal test is equivalent to a presentation
of the pulled sheaf on that section by the pullback of its original
direct image. -/
theorem graphLineIdeal_le_ker_iff_iso_pushforward (t : SplitEpi q)
    [IsAffineHom t.section_] :
    f.graphLineIdeal M ≤ (t.section_ ≫ p).ker ↔
      Nonempty ((pullback p).obj M.obj.of ≅
        (pushforward t.section_).obj ((pullback g).obj ((pushforward f).obj M.obj.of))) := by
  obtain ⟨hQ, hM, ha, hL⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  obtain ⟨s, hs, he, ⟨e⟩⟩ := f.exists_section_of_invertible_pushforward M.obj.of hM hL
  let L : InvertibleSheaf S := ⟨_, hL⟩
  let d := (pullback p).mapIso e ≪≫ (H.isPullback_baseChangeSection s).flip.pushforwardLineIso.app L
  rw [H.graphLineIdeal_le_ker_iff_eq M s ((f.graphLineIdeal_eq M hM).trans he.symm)]
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (H.isPullback_baseChangeSection s).flip hs
  exact ⟨fun h ↦ h.symm ▸ ⟨d⟩, fun ⟨a⟩ ↦ Scheme.Hom.eq_of_iso_pushforward_line t _
    ((InvertibleSheaf.pullback g).obj L) (a.symm ≪≫ d)⟩

end CategoryTheory.IsPullback
