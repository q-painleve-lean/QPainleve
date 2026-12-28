/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-! # Transport of sections through specified pullback squares -/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] {S T U X Y Z : C}
    {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) (s : SplitEpi f)

/-- Transport a chosen section to a given cartesian square. -/
def baseChangeSection : SplitEpi q where
  section_ := H.lift (g ≫ s.section_) (𝟙 T) (by simp)
  id := H.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem baseChangeSection_fst :
    (H.baseChangeSection s).section_ ≫ p = g ≫ s.section_ :=
  H.lift_fst _ _ _

/-- The transported section is determined by its map to the original space. -/
theorem eq_baseChangeSection_iff (t : SplitEpi q) :
    t = H.baseChangeSection s ↔ t.section_ ≫ p = g ≫ s.section_ := by
  refine ⟨fun h ↦ h.symm ▸ H.baseChangeSection_fst s, fun h ↦ ?_⟩
  have he : t.section_ = (H.baseChangeSection s).section_ :=
    H.hom_ext (h.trans (H.baseChangeSection_fst s).symm)
      (t.id.trans (H.baseChangeSection s).id.symm)
  exact SplitEpi.ext he

/-- The square on the two sections is itself cartesian. -/
theorem isPullback_baseChangeSection :
    IsPullback (H.baseChangeSection s).section_ g p s.section_ :=
  .of_right (by simpa only [(H.baseChangeSection s).id, s.id] using IsPullback.id_horiz g)
    (H.baseChangeSection_fst s) H.flip

/-- On the chosen pullback this is the usual pullback of a section. -/
@[simp] theorem baseChangeSection_of_hasPullback [HasPullback f g] :
    (IsPullback.of_hasPullback f g).baseChangeSection s = s.pullback g := by
  symm
  exact ((IsPullback.of_hasPullback f g).eq_baseChangeSection_iff s _).mpr
    (s.pullback_section_fst g)

@[simp] theorem baseChangeSection_id :
    (IsPullback.id_horiz f).baseChangeSection s = s := by
  symm
  exact ((IsPullback.id_horiz f).eq_baseChangeSection_iff s _).mpr (by simp)

/-- Transport along two successive changes agrees with transport along their paste. -/
theorem baseChangeSection_paste_horiz {a : Z ⟶ Y} {b : Z ⟶ U} {k : U ⟶ T}
    (K : IsPullback a b q k) :
    (K.paste_horiz H).baseChangeSection s = K.baseChangeSection (H.baseChangeSection s) := by
  symm
  rw [eq_baseChangeSection_iff, ← Category.assoc, K.baseChangeSection_fst,
    Category.assoc, H.baseChangeSection_fst, Category.assoc]

end CategoryTheory.IsPullback
