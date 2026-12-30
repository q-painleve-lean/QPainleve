/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Transport of a single-degree presentation under cohomology comparison -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe v v'

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{v} C]

private theorem nonempty_iso_singleFunctor_iff_exists (K : DerivedCategory C) (n : ℤ) (M : C) :
    Nonempty (K ≅ (singleFunctor C n).obj M) ↔
      ∃ N, Nonempty (N ≅ M) ∧ Nonempty (K ≅ (singleFunctor C n).obj N) :=
  ⟨fun h ↦ ⟨M, ⟨Iso.refl M⟩, h⟩,
    fun ⟨_, ⟨d⟩, ⟨e⟩⟩ ↦ ⟨e ≪≫ (singleFunctor C n).mapIso d⟩⟩

/-- Recognition of a single object with a specified coefficient by
vanishing in the other degrees and identification in its own degree. -/
theorem nonempty_iso_singleFunctor_iff (K : DerivedCategory C) (n : ℤ) (M : C) :
    Nonempty (K ≅ (singleFunctor C n).obj M) ↔
      (∀ i, i ≠ n → IsZero ((homologyFunctor C i).obj K)) ∧
        Nonempty ((homologyFunctor C n).obj K ≅ M) := by
  let P : ObjectProperty C := fun N ↦ Nonempty (N ≅ M)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨d⟩ ↦ ⟨e.symm ≪≫ d⟩⟩
  exact (nonempty_iso_singleFunctor_iff_exists K n M).trans (exists_iso_singleFunctor_iff P K n)

end DerivedCategory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{v'} D]
    (G : C ⥤ D) {K : DerivedCategory C} {L : DerivedCategory D} (n : ℤ)
    (hz : ∀ i, i ≠ n → (IsZero ((homologyFunctor D i).obj L) ↔
      IsZero ((homologyFunctor C i).obj K)))
    (e : (homologyFunctor D n).obj L ≅ G.obj ((homologyFunctor C n).obj K))

include hz e

/-- Only vanishing outside the prescribed degree and comparison in that
degree are needed. Neither complex needs to be bounded. -/
theorem exists_iso_singleFunctor_iff_of_homology
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] :
    (∃ N, P N ∧ Nonempty (L ≅ (singleFunctor D n).obj N)) ↔
      ∃ M, P (G.obj M) ∧ Nonempty (K ≅ (singleFunctor C n).obj M) := by
  change _ ↔ ∃ M, P.inverseImage G M ∧ _
  rw [exists_iso_singleFunctor_iff, exists_iso_singleFunctor_iff]
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun hi ↦ hz i hi) (P.prop_iff_of_iso e)

/-- Transport a presentation by a specified coefficient object. -/
theorem nonempty_iso_singleFunctor_iff_of_homology (N : D) :
    Nonempty (L ≅ (singleFunctor D n).obj N) ↔
      ∃ M, Nonempty (G.obj M ≅ N) ∧ Nonempty (K ≅ (singleFunctor C n).obj M) := by
  let P : ObjectProperty D := fun M ↦ Nonempty (M ≅ N)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨d⟩ ↦ ⟨e.symm ≪≫ d⟩⟩
  exact (nonempty_iso_singleFunctor_iff_exists L n N).trans
    (exists_iso_singleFunctor_iff_of_homology G n hz e P)

end CategoryTheory.Functor
