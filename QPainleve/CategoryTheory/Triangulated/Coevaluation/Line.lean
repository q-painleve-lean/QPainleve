/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Linear.ScalarEndomorphism
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Localization.Bousfield

/-!
# Coevaluation in one degree

For a single one-dimensional Hom group the universal arrows to a shift
of the generator are exactly the nonzero ones. This also characterizes
all trivializations of the target of an arbitrary coevaluation triangle.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]

namespace ObjectProperty

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C] {E X : C} {d : ℤ}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))

include ho in
/-- With both Hom families supported in one degree only a single map needs testing. -/
theorem leftOrthogonal_obj₁_iff_bijective_precomp_of_iso_shift {T : Triangle C}
    (hT : T ∈ distTriang _) (e : T.obj₃ ≅ E⟦d⟧)
    (hx : ∀ n : ℤ, n ≠ d → Subsingleton (T.obj₂ ⟶ E⟦n⟧)) :
    (singleton E).triangEnvelope.leftOrthogonal T.obj₁ ↔
      Function.Bijective (fun g : T.obj₃ ⟶ E⟦d⟧ ↦ T.mor₂ ≫ g) := by
  rw [leftOrthogonal_obj₁_iff_bijective_precomp hT E]
  refine ⟨fun h ↦ h d, fun h n ↦ ?_⟩
  by_cases hn : n = d
  · exact hn.symm ▸ h
  have := hx n hn
  have hz (g : T.obj₃ ⟶ E⟦n⟧) : e.inv ≫ g = 0 :=
    (homOrthogonal_shifts ho).eq_zero (Ne.symm hn) _
  exact ⟨fun a b _ ↦ (cancel_epi e.inv).mp ((hz a).trans (hz b).symm),
    fun g ↦ ⟨0, Subsingleton.elim _ g⟩⟩

variable {k : Type*} [Field k] [Linear k C] [(shiftFunctor C d).Linear k]
    (hEnd : Function.Surjective (algebraMap k (End E)))

include ho hEnd

/-- A triangle ending in the expected shift is the orthogonal decomposition
if and only if its second arrow is nonzero. -/
theorem leftOrthogonal_obj₁_iff_mor₂_ne_zero {T : Triangle C}
    (hT : T ∈ distTriang _) (e : T.obj₃ ≅ E⟦d⟧)
    (hx : ∀ n : ℤ, n ≠ d → Subsingleton (T.obj₂ ⟶ E⟦n⟧))
    (hr : Module.finrank k (T.obj₂ ⟶ E⟦d⟧) = 1) :
    (singleton E).triangEnvelope.leftOrthogonal T.obj₁ ↔ T.mor₂ ≠ 0 := by
  rw [leftOrthogonal_obj₁_iff_bijective_precomp_of_iso_shift ho hT e hx]
  exact Linear.bijective_precomp_iff_ne_zero_of_finrank_eq_one e
    ((shiftFunctor C d).surjective_algebraMap_end hEnd) hr _

variable (hx : ∀ n : ℤ, n ≠ d → Subsingleton (X ⟶ E⟦n⟧))
    (hr : Module.finrank k (X ⟶ E⟦d⟧) = 1)

include hx hr in
/-- Each nonzero class in the unique contributing degree is universal for maps
to the entire thick envelope. -/
theorem isLocal_triangEnvelope_iff_ne_zero (f : X ⟶ E⟦d⟧) :
    isLocal (singleton E).triangEnvelope f ↔ f ≠ 0 := by
  obtain ⟨B, u, v, hT⟩ := distinguished_cocone_triangle₁ f
  exact (leftOrthogonal_obj₁_iff_isLocal (singleton E).triangEnvelope hT).symm.trans
    (leftOrthogonal_obj₁_iff_mor₂_ne_zero ho hEnd hT (Iso.refl _) hx hr)

include hx hr in
/-- There exists a coevaluation with target exactly the specified shift.
This construction needs no idempotent completeness. -/
theorem exists_coevaluation_to_shift :
    ∃ (B : C) (u : B ⟶ X) (f : X ⟶ E⟦d⟧) (v : E⟦d⟧ ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk u f v ∈ distTriang _ ∧ (singleton E).triangEnvelope.leftOrthogonal B ∧
        f ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (X ⟶ E⟦d⟧) by lia)
  obtain ⟨f, hf⟩ := exists_ne (0 : X ⟶ E⟦d⟧)
  obtain ⟨B, u, v, hT⟩ := distinguished_cocone_triangle₁ f
  exact ⟨B, u, f, v, hT,
    (leftOrthogonal_obj₁_iff_mor₂_ne_zero ho hEnd hT (Iso.refl _) hx hr).mpr hf, hf⟩

/-- Trivializations of the target of an arbitrary coevaluation are in bijection
with nonzero classes. The isomorphism carrying the universal arrow to a given
class is unique, even when only thick generation of the target is known. -/
theorem existsUnique_iso_shift_iff_ne_zero {T : Triangle C}
    (hT : T ∈ distTriang _) (hB : (singleton E).triangEnvelope.leftOrthogonal T.obj₁)
    (hY : (singleton E).triangEnvelope T.obj₃)
    (hz : ∀ n : ℤ, n ≠ d → Subsingleton (T.obj₂ ⟶ E⟦n⟧))
    (hl : Module.finrank k (T.obj₂ ⟶ E⟦d⟧) = 1) (f : T.obj₂ ⟶ E⟦d⟧) :
    (∃! i : T.obj₃ ≅ E⟦d⟧, T.mor₂ ≫ i.hom = f) ↔ f ≠ 0 := by
  have ht := (leftOrthogonal_obj₁_iff_isLocal (singleton E).triangEnvelope hT).mp hB
  have hE := (singleton E).triangEnvelope.le_shift d E
    ((singleton E).le_triangEnvelope E (by simp))
  constructor
  · rintro ⟨i, rfl, _⟩ he
    exact (leftOrthogonal_obj₁_iff_mor₂_ne_zero ho hEnd hT i hz hl).mp hB
      ((cancel_mono i.hom).mp (by simpa using he))
  · intro hn
    have hf := (isLocal_triangEnvelope_iff_ne_zero ho hEnd hz hl f).mpr hn
    have hi := comp_isoOfIsLocal_hom ht hf hY hE
    exact ⟨isoOfIsLocal ht hf hY hE, hi, fun j hj ↦
      Iso.ext ((ht _ hE).injective (hj.trans hi.symm))⟩

end ObjectProperty

end CategoryTheory
