/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism

/-! # Isomorphisms between functor values -/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

variable (F : C ⥤ D)

/-- An isomorphism to a specified functor value can equivalently be given
using any isomorphic representative of the input. -/
theorem nonempty_iso_obj_iff_exists (K : D) (M : C) :
    Nonempty (K ≅ F.obj M) ↔ ∃ N, Nonempty (N ≅ M) ∧ Nonempty (K ≅ F.obj N) :=
  ⟨fun h ↦ ⟨M, ⟨Iso.refl M⟩, h⟩, fun ⟨_, ⟨d⟩, ⟨e⟩⟩ ↦ ⟨e ≪≫ F.mapIso d⟩⟩

variable [F.Full] [F.ReflectsIsomorphisms]

/-- Every isomorphism between images lifts along a full functor
reflecting isomorphisms. -/
theorem mapIso_surjective {X Y : C} :
    Function.Surjective (F.mapIso (X := X) (Y := Y)) := by
  intro e
  obtain ⟨f, hf⟩ := F.map_surjective e.hom
  have : IsIso (F.map f) := hf.symm ▸ e.isIso_hom
  have : IsIso f := isIso_of_reflects_iso f F
  exact ⟨asIso f, Iso.ext hf⟩

/-- A full functor reflecting isomorphisms lifts automorphisms. -/
theorem mapAut_surjective (X : C) : Function.Surjective (F.mapAut X) := by
  intro e
  obtain ⟨a, ha⟩ := F.mapIso_surjective e.asIso
  exact ⟨.of a, Aut.ext ha⟩

end CategoryTheory.Functor
