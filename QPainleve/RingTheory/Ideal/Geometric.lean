/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Testing the unit ideal over a base algebra -/

public section

universe u

/-- An extended ideal is the unit ideal exactly when it vanishes at no
geometric point of the test algebra. -/
theorem Ideal.map_eq_top_iff_forall_geometric {R : Type*} [CommRing R] (I : Ideal R)
    (S : Type u) [CommRing S] [Algebra R S] :
    Ideal.map (algebraMap R S) I = ⊤ ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K], ¬ I ≤ RingHom.ker (algebraMap R K) := by
  constructor
  · intro h K _ _ _ _ _ hk
    rw [IsScalarTower.algebraMap_eq R S K, ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap,
      h, top_le_iff] at hk
    exact RingHom.ker_ne_top _ hk
  · intro h
    by_contra hn
    obtain ⟨J, hi, hI⟩ := Ideal.ne_top_iff_exists_maximal.mp hn
    let K := AlgebraicClosure J.ResidueField
    apply h K
    rw [IsScalarTower.algebraMap_eq R S K, ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap,
      IsScalarTower.algebraMap_eq S J.ResidueField K,
      RingHom.ker_comp_of_injective _ (algebraMap J.ResidueField K).injective,
      Ideal.ker_algebraMap_residueField]
    exact hI
