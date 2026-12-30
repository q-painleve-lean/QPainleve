/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Adjunction.IsoLocus
public import TauCeti.CategoryTheory.Triangulated.IsoLocus
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.CategoryTheory.Triangulated.Generators

/-! # Images of thick envelopes under a left adjoint -/

public section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Pretriangulated
open CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [L.CommShift ℤ] [R.CommShift ℤ] [a.CommShift ℤ] [L.IsTriangulated]

/-- If the unit is invertible on the generators, the image of their thick envelope
is already closed under shifts, triangles and retracts. -/
theorem map_triangEnvelope_eq_of_le_isoLocus_unit
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] {P : ObjectProperty C}
    (h : P ≤ NatTrans.isoLocus a.unit) :
    P.triangEnvelope.map L = (P.map L).triangEnvelope := by
  have := a.isTriangulated_rightAdjoint
  rw [← L.triangEnvelope_map_triangEnvelope]
  by_cases hP : P.Nonempty
  · have hu := (NatTrans.triangEnvelope_le_isoLocus_iff _).mpr h
    rw [a.map_eq_inverseImage_inf_isoLocus_counit hu]
    exact le_antisymm (le_triangEnvelope _)
      ((triangEnvelope_le_iff _).mpr le_rfl)
  · have hb : (⊥ : ObjectProperty C).map L = ⊥ :=
      bot_unique fun _ ⟨_, hx, _⟩ ↦ False.elim hx
    rw [P.not_nonempty_iff_eq_bot.mp hP, triangEnvelope_bot, hb, triangEnvelope_bot]

/-- A unit test on generators identifies the image of their thick envelope using
any choice of isomorphic representatives for the images of the individual generators. -/
theorem map_triangEnvelope_ofObj_eq
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D]
    {ι : Type*} (X : ι → C) (Y : ι → D)
    (hu : ∀ i, IsIso (a.unit.app (X i))) (e : ∀ i, Nonempty (L.obj (X i) ≅ Y i)) :
    (ofObj X).triangEnvelope.map L = (ofObj Y).triangEnvelope := by
  have h : ofObj X ≤ NatTrans.isoLocus a.unit := by
    rw [ofObj_le_iff]
    exact fun i ↦ (NatTrans.isoLocus_iff _ _).mpr (hu i)
  rw [a.map_triangEnvelope_eq_of_le_isoLocus_unit h]
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hx : (ofObj X).map L = ⊥ := bot_unique fun _ ⟨_, ⟨i⟩, _⟩ ↦ (he.false i).elim
    have hy : ofObj Y = ⊥ := bot_unique fun _ ⟨i⟩ ↦ (he.false i).elim
    rw [hx, hy]
  | inr hn =>
    apply le_antisymm
    · rw [triangEnvelope_le_iff, map_le_iff, ofObj_le_iff]
      intro i
      obtain ⟨u⟩ := e i
      exact (ofObj Y).triangEnvelope.prop_of_iso u.symm
        ((ofObj Y).le_triangEnvelope _ (ofObj_apply _ i))
    · exact monotone_triangEnvelope ((ofObj_le_iff _ _).mpr fun i ↦
        ⟨X i, ofObj_apply _ i, e i⟩)

end CategoryTheory.Adjunction
