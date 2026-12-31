/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Ideal.TensorProduct

/-! # Descent of ideals from their two extensions to the overlap -/

public section

open Algebra.TensorProduct

namespace Ideal

variable {R S : Type*} [CommRing R]

/-- Along a flat map an ideal is extended from its contraction if the
extension along the first projection is contained in the second. -/
theorem map_comap_eq_of_map_includeLeft_le [Ring S] [Algebra R S] [Module.Flat R S]
    (I : Ideal S) [I.IsTwoSided]
    (h : I.map (includeLeftRingHom (R := R) (B := S)) ≤ I.map includeRightRingHom) :
    (I.comap (algebraMap R S)).map (algebraMap R S) = I := by
  refine le_antisymm Ideal.map_comap_le ?_
  rw [Ideal.map_comap_algebraMap_eq_of_flat (R := R) (S := S) I,
    ← Ideal.map_le_iff_le_comap]
  exact h

/-- An ideal with compatible pullbacks to the twofold overlap descends uniquely
along a faithfully flat map. One containment suffices. -/
theorem existsUnique_map_eq_of_map_includeLeft_le [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (I : Ideal S)
    (h : I.map (includeLeftRingHom (R := R) (B := S)) ≤ I.map includeRightRingHom) :
    ∃! J : Ideal R, J.map (algebraMap R S) = I :=
  ⟨_, I.map_comap_eq_of_map_includeLeft_le h,
    fun _ hj ↦ Ideal.map_injective_of_faithfullyFlat
      (hj.trans (I.map_comap_eq_of_map_includeLeft_le h).symm)⟩

end Ideal
