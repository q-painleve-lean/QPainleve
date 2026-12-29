/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Endomorphism
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Scalar endomorphisms under linear functors and on a Hom line -/

public section

open CategoryTheory

namespace CategoryTheory

/-- A full linear functor preserves the scalar endomorphism condition. -/
theorem Functor.surjective_algebraMap_end {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {R : Type*} [CommSemiring R]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] {E : C}
    (h : Function.Surjective (algebraMap R (End E))) :
    Function.Surjective (algebraMap R (End (F.obj E))) := by
  have he : algebraMap R (End (F.obj E)) =
      (F.mapEndAlgHom R E) ∘ (algebraMap R (End E)) := by
    funext r
    exact ((F.mapEndAlgHom R E).commutes r).symm
  rw [he]
  exact ((F.mapEndAlgHom_surjective_iff R E).mpr F.map_surjective).comp h

variable {C : Type*} [Category* C] [Preadditive C]

/-- Test precomposition against an object with scalar endomorphisms when the
target Hom space is a line. No basis of this line is fixed. -/
theorem Linear.bijective_precomp_iff_ne_zero_of_finrank_eq_one
    {k : Type*} [Field k] [Linear k C] {X Y E : C} (e : Y ≅ E)
    (h : Function.Surjective (algebraMap k (End E)))
    (hr : Module.finrank k (X ⟶ E) = 1) (f : X ⟶ Y) :
    Function.Bijective (fun g : Y ⟶ E ↦ f ≫ g) ↔ f ≠ 0 := by
  constructor
  · intro hb hf
    have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (X ⟶ E) by lia)
    obtain ⟨x, hx⟩ := exists_ne (0 : X ⟶ E)
    obtain ⟨g, rfl⟩ := hb.surjective x
    exact hx (by simp [hf])
  intro hf
  have hn : f ≫ e.hom ≠ 0 := fun he ↦ hf ((cancel_mono e.hom).mp (by simpa using he))
  have hs (g : Y ⟶ E) : ∃ c : k, c • e.hom = g := by
    obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective h (e.inv ≫ g)
    exact ⟨c, by simpa using congrArg (e.hom ≫ ·) hc⟩
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    exact congrArg (· • e.hom) (smul_left_injective k hn (a₁ := x) (a₂ := y)
      (by simpa using hab))
  · intro g
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn).mp hr g
    exact ⟨c • e.hom, by simpa using hc⟩

end CategoryTheory
