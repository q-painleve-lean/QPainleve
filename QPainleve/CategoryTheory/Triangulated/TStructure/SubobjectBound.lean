/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate

/-! # Testing subobject inequalities in an intermediate heart

Read an invariant on two successive cohomology objects with opposite signs.
For an object of an intermediate heart, the lower one, appropriately shifted,
is a canonical subobject. It detects failure of an index bound without a
maximal destabilizing subobject or a finiteness assumption on the heart.
-/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (n : ℤ)

local notation "upper " X:arg => CategoryTheory.Functor.obj (t.homologyZero.shift n) X
local notation "lower " X:arg => CategoryTheory.Functor.obj (t.homologyZero.shift (n - 1)) X

section

variable {A : Type*} [SubtractionMonoid A] (f : t.heart.FullSubcategory → A)

/-- Evaluate an invariant of the heart on two adjacent cohomology objects,
with the higher one counted positively. -/
@[expose] def cohomologyDifference (X : C) : A := f (upper X) - f (lower X)

variable (hz : ∀ M, IsZero M → f M = 0)

include hz in
/-- Above the lower degree only the upper term contributes. -/
theorem cohomologyDifference_of_isGE (X : C) [t.IsGE X n] :
    t.cohomologyDifference n f X = f (upper X) := by
  rw [cohomologyDifference, hz _ (t.isZero_homologyZero_shift_obj_of_isGE X n (n - 1) (by lia)),
    sub_zero]

include hz in
/-- Below the upper cutoff the difference is the negative lower term. -/
theorem cohomologyDifference_truncLT
    (he : ∀ {M N}, (M ≅ N) → f M = f N) (X : C) :
    t.cohomologyDifference n f ((t.truncLT n).obj X) = -f (lower X) := by
  have := t.isLE_truncLT_obj X n (n - 1)
  have := t.isIso_homologyZero_shift_map_truncLTι X (n - 1) n (by lia)
  rw [cohomologyDifference, hz _
    (t.isZero_homologyZero_shift_obj_of_isLE _ (n - 1) n (by lia)), zero_sub,
    he (asIso ((t.homologyZero.shift (n - 1)).map ((t.truncLTι n).app X)))]
  rfl

end

namespace IsIntermediate

variable {v : TStructure C} {t n} (h : v.IsIntermediate t n)
    (X : v.heart.FullSubcategory)

include h in
/-- Within the intermediate heart, the lower cohomology detects the upper degree. -/
theorem isGE_iff_isZero_lowerHomology :
    t.IsGE X.obj n ↔ IsZero (lower X.obj) := by
  refine ⟨fun _ ↦ t.isZero_homologyZero_shift_obj_of_isGE X.obj n (n - 1) (by lia), fun hz ↦ ?_⟩
  have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
  rw [t.isGE_iff_isZero_truncLT_obj]
  exact ((shiftFunctor C (1 - n)).map_isZero (t.heart.ι.map_isZero hz)).of_iso
    (t.truncLTIsoShiftHomologyZero X.obj n)

variable (r χ : t.heart.FullSubcategory → ℤ)
    (hr : ∀ M, IsZero M → r M = 0) (hχ : ∀ M, IsZero M → χ M = 0)
    {d : ℤ} (hd : 0 < d) (hle : ∀ M, d * χ M ≤ r M)

local notation "R" => t.cohomologyDifference n r
local notation "E" => t.cohomologyDifference n χ

include h hr hχ hd hle in
/-- Every subobject of an object in the upper degree is itself concentrated
there. Below the threshold the integral index is therefore nonpositive. -/
theorem cohomologyDifference_nonpos_of_mono [t.IsGE X.obj n]
    {Y : v.heart.FullSubcategory} (i : Y ⟶ X) [Mono i] (hy : R Y.obj < d) :
    E Y.obj ≤ 0 := by
  have := h.isGE_of_mono i
  rw [cohomologyDifference_of_isGE _ _ _ hr] at hy
  rw [cohomologyDifference_of_isGE _ _ _ hχ]
  by_contra! hpos
  exact hy.not_ge ((le_mul_of_one_le_right hd.le (show 1 ≤ χ (upper Y.obj) by lia)).trans (hle _))

variable (er : ∀ {M N}, (M ≅ N) → r M = r N)
    (eχ : ∀ {M N}, (M ≅ N) → χ M = χ N)

include h hr er in
/-- Positivity on nonzero subobjects forces negativity on the lower
ordinary cohomology whenever it is present. -/
theorem neg_of_not_isZero_lowerHomology
    (hp : ∀ ⦃Y : v.heart.FullSubcategory⦄ (i : Y ⟶ X) [Mono i],
      ¬IsZero Y → 0 < R Y.obj) (hne : ¬IsZero (lower X.obj)) :
    r (lower X.obj) < 0 := by
  have hn : ¬IsZero (h.truncation.obj X).X₁ := by
    intro hz
    apply hne
    rw [← h.isGE_iff_isZero_lowerHomology, t.isGE_iff_isZero_truncLT_obj]
    have he := v.heart.ι.map_isZero hz
    change IsZero (h.truncation.obj X).X₁.obj at he
    rwa [truncation_obj_X₁_obj] at he
  have hl := @hp _ (h.truncation.obj X).f (h.shortExact_truncation X).mono_f hn
  rwa [truncation_obj_X₁_obj, cohomologyDifference_truncLT _ _ _ hr er, neg_pos] at hl

include h in
/-- The upper quotient has exactly the invariant of the upper cohomology. -/
theorem cohomologyDifference_truncation_X₃ {A : Type*} [SubtractionMonoid A]
    (f : t.heart.FullSubcategory → A) (hz : ∀ M, IsZero M → f M = 0)
    (he : ∀ {M N}, (M ≅ N) → f M = f N) :
    t.cohomologyDifference n f (h.truncation.obj X).X₃.obj = f (upper X.obj) := by
  have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
  have := t.isIso_homologyZero_shift_map_truncGEπ_of_isLE X.obj n
  rw [truncation_obj_X₃_obj, cohomologyDifference_of_isGE _ _ _ hz]
  exact (he (asIso ((t.homologyZero.shift n).map ((t.truncGEπ n).app X.obj)))).symm

include h hr hχ hd hle er eχ in
/-- The canonical lower truncation violates the index bound whenever the
lower cohomology has negative rank and the upper one has positive rank.
The range condition needs only a bound on the total rank. -/
theorem truncation_violates_index_bound
    (hl : r (lower X.obj) < 0) (hu : 0 < r (upper X.obj)) (hx : R X.obj ≤ d) :
    let S := (h.truncation.obj X).X₁
    0 < R S.obj ∧ R S.obj < d ∧ 0 < E S.obj := by
  dsimp only
  rw [truncation_obj_X₁_obj]
  rw [cohomologyDifference_truncLT _ _ _ hr er, cohomologyDifference_truncLT _ _ _ hχ eχ]
  rw [cohomologyDifference] at hx
  refine ⟨neg_pos.mpr hl, by lia, neg_pos.mpr ?_⟩
  exact neg_of_mul_neg_right (lt_of_le_of_lt (hle _) hl) hd.le

include h hr hχ hd hle er eχ in
/-- If the lower piece is present it destabilizes, and if it vanishes
every subobject of intermediate rank satisfies the bound. -/
theorem forall_mono_cohomologyDifference_nonpos_iff_isGE
    (hl : ¬IsZero (lower X.obj) → r (lower X.obj) < 0)
    (hu : 0 < r (upper X.obj)) (hx : R X.obj ≤ d) :
    (∀ ⦃Y : v.heart.FullSubcategory⦄ (i : Y ⟶ X) [Mono i], 0 < R Y.obj →
      R Y.obj < d → E Y.obj ≤ 0) ↔ t.IsGE X.obj n := by
  constructor
  · intro test
    rw [h.isGE_iff_isZero_lowerHomology]
    by_contra hne
    obtain ⟨hp, hlt, hpos⟩ :=
      h.truncation_violates_index_bound X r χ hr hχ hd hle er eχ (hl hne) hu hx
    exact hpos.not_ge (@test _ (h.truncation.obj X).f (h.shortExact_truncation X).mono_f hp hlt)
  · intro hX Y i _ _ hlt
    exact h.cohomologyDifference_nonpos_of_mono X r χ hr hχ hd hle i hlt

end IsIntermediate

end CategoryTheory.Triangulated.TStructure
