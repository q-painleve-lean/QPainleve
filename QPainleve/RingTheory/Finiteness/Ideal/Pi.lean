/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Finiteness.Ideal

/-! # Finite generation of ideals over products -/

public section

namespace Ideal

variable {ι : Type*} [Finite ι] {A : ι → Type*}

/-- An ideal of a finite product is finitely generated exactly when all its
projections are. The generators can be lifted one coordinate at a time. -/
theorem fg_iff_forall_map_evalRingHom [∀ i, Semiring (A i)] (K : Ideal (∀ i, A i)) :
    K.FG ↔ ∀ i, (K.map (Pi.evalRingHom A i)).FG := by
  refine ⟨fun h i ↦ Ideal.FG.map h _, fun h ↦ ?_⟩
  choose s hs he using fun i ↦ Submodule.fg_def.mp (h i)
  have hh (i : ι) (x : s i) : ∃ y ∈ K, Pi.evalRingHom A i y = (x : A i) := by
    apply (Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval _)).mp
    rw [← he i]
    exact Submodule.subset_span x.property
  choose y hy ey using hh
  let S := ⋃ i, Set.range (y i)
  have hS : S.Finite := Set.finite_iUnion fun i ↦ by
    have := (hs i).to_subtype
    exact Set.finite_range _
  refine Submodule.fg_def.mpr ⟨S, hS, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · intro z hz
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hz
    exact hy i x
  · apply (Ideal.piOrderIso (R := A)).le_iff_le.mp
    intro i
    change K.map (Pi.evalRingHom A i) ≤ (Ideal.span S).map (Pi.evalRingHom A i)
    rw [← he i, Ideal.map_span]
    refine Submodule.span_mono fun x hx ↦ ?_
    exact ⟨y i ⟨x, hx⟩, Set.mem_iUnion.mpr ⟨i, _, rfl⟩, ey i ⟨x, hx⟩⟩

/-- Finite generation can be tested after extension to each member of a
finite family with faithfully flat product. -/
theorem fg_iff_forall_map_of_faithfullyFlat_pi {R : Type*} [CommRing R]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [Module.FaithfullyFlat R (∀ i, A i)] (I : Ideal R) :
    I.FG ↔ ∀ i, (I.map (algebraMap R (A i))).FG := by
  refine ⟨fun h i ↦ Ideal.FG.map h _, fun h ↦ ?_⟩
  apply Ideal.FG.of_FG_map_of_faithfullyFlat (S := ∀ i, A i)
  rw [fg_iff_forall_map_evalRingHom]
  intro i
  rw [Ideal.map_map]
  exact h i

end Ideal
