/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Line
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-! # Prescribing the boundary of a coevaluation triangle -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- If the third vertex of a triangle is identified with a suspension,
realize the prescribed identification by a boundary, keeping the first
arrow unchanged. -/
theorem Pretriangulated.exists_distinguished_mk_of_iso_shift
    {T : Triangle C} (hT : T ∈ distTriang _) {Y : C} (e : T.obj₃ ≅ Y⟦(1 : ℤ)⟧) :
    ∃ i : Y ⟶ T.obj₁, Triangle.mk i T.mor₁ (T.mor₂ ≫ e.hom) ∈ distTriang _ := by
  let f := e.inv ≫ T.mor₃
  refine ⟨(shiftFunctor C (1 : ℤ)).preimage (-f), ?_⟩
  apply (rotate_distinguished_triangle _).mpr
  change Triangle.mk T.mor₁ (T.mor₂ ≫ e.hom)
    (-((shiftFunctor C (1 : ℤ)).map ((shiftFunctor C (1 : ℤ)).preimage (-f)))) ∈ distTriang _
  rw [Functor.map_preimage, neg_neg]
  simpa only [Iso.refl_hom, Iso.refl_inv, Functor.map_id, Category.id_comp,
    Category.comp_id] using distinguished_mk_of_iso hT (Iso.refl _) (Iso.refl _) e

namespace ObjectProperty

variable {k : Type*} [Field k] [Linear k C] {E Y : C} {d : ℤ}
    [(shiftFunctor C d).Linear k]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Surjective (algebraMap k (End E)))
    {T : Triangle C} (hT : T ∈ distTriang _)
    (hA : (singleton E).triangEnvelope.leftOrthogonal T.obj₁)
    (hY : (singleton E).triangEnvelope T.obj₃)
    (hx : ∀ n : ℤ, n ≠ d → Subsingleton (T.obj₂ ⟶ E⟦n⟧))
    (hr : Module.finrank k (T.obj₂ ⟶ E⟦d⟧) = 1)
    (e : E⟦d⟧ ≅ Y⟦(1 : ℤ)⟧)

include ho hEnd hT hA hY hx hr e

/-- A coevaluation whose only coefficient is a line yields a triangle
with any prescribed nonzero boundary in the contributing degree. -/
theorem exists_distinguished_mk_of_leftOrthogonal_of_ne_zero
    {δ : T.obj₂ ⟶ Y⟦(1 : ℤ)⟧} (hδ : δ ≠ 0) :
    ∃ i : Y ⟶ T.obj₁, Triangle.mk i T.mor₁ δ ∈ distTriang _ := by
  have hn : δ ≫ e.inv ≠ 0 := by simpa using hδ
  obtain ⟨a, ha, -⟩ :=
    (existsUnique_iso_shift_iff_ne_zero ho hEnd hT hA hY hx hr _).mpr hn
  have he : T.mor₂ ≫ (a ≪≫ e).hom = δ := by rw [Iso.trans_hom, ← Category.assoc, ha]; simp
  rw [← he]
  exact exists_distinguished_mk_of_iso_shift hT (a ≪≫ e)

/-- Recover a triangle with nonzero boundary without fixing a generator
of the one-dimensional space of maps. -/
theorem exists_distinguished_mk_of_leftOrthogonal_of_finrank_eq_one :
    ∃ (i : Y ⟶ T.obj₁) (δ : T.obj₂ ⟶ Y⟦(1 : ℤ)⟧),
      Triangle.mk i T.mor₁ δ ∈ distTriang _ ∧ δ ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (T.obj₂ ⟶ E⟦d⟧) by lia)
  obtain ⟨f, hf⟩ := exists_ne (0 : T.obj₂ ⟶ E⟦d⟧)
  have hn : f ≫ e.hom ≠ 0 := by simpa using hf
  obtain ⟨i, hi⟩ :=
    exists_distinguished_mk_of_leftOrthogonal_of_ne_zero ho hEnd hT hA hY hx hr e hn
  exact ⟨i, _, hi, hn⟩

end ObjectProperty

end CategoryTheory
