/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Fan.Ray
public import TauCeti.Geometry.Toric.Algebraic.Fan.Hirzebruch

import QPainleve.Geometry.Toric.Algebraic.Surface.TwoDimensional

/-!
# Hirzebruch fans in a prescribed basis

In a given rank-two lattice basis `b`, swapping the basis vectors relates Tau Ceti's
`TauCeti.Toric.Fan.hirzebruch` directly to the fan with primitive ray generators
`b 0, b 1, -b 0, n • b 0 - b 1`, giving existence and uniqueness for every integer index `n`.

See [Vakil, *Complex Algebraic Surfaces*, Class 17, §2][Vakil] for the role of
the Hirzebruch surfaces in the classification of minimal rational surfaces.

## Main declarations

* `TauCeti.Toric.Fan.primitiveGenerator_hirzebruchRay` and
  `TauCeti.Toric.Fan.hirzebruchRayEquiv`: primitive generators and enumeration of the four rays
  of Tau Ceti's `Fan.hirzebruch`.
* `TauCeti.Toric.Fan.hirzebruch_range_primitiveGenerator` and
  `TauCeti.Toric.Fan.existsUnique_hirzebruch_fan`: existence and uniqueness of the complete
  regular fan with Hirzebruch rays `{b 0, b 1, -b 0, n • b 0 - b 1}`.

[Vakil]: https://math.stanford.edu/~vakil/02-245/sclass17A.pdf
-/

public section

open Module

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The primitive generator of the `j`-th ray of Tau Ceti's Hirzebruch fan `Fan.hirzebruch b k hi`
is `hirzebruchGenerator b k j`. -/
@[simp]
theorem primitiveGenerator_hirzebruchRay (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) (j : Fin 4) :
    (hirzebruchRay hi b k j).primitiveGenerator = hirzebruchGenerator b k j := by
  refine (hirzebruchRay hi b k j).primitiveGenerator_eq_iff.mpr ⟨?_, ?_⟩
  · rw [hirzebruchRay_toCone_val, hirzebruchCone_def]
    exact PointedCone.subset_hull
      ⟨hirzebruchGenerator b k j, ⟨j, Set.mem_singleton j, rfl⟩, rfl⟩
  · have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
      (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) j
    rcases hj with rfl | rfl | rfl | rfl
    · simpa only [hirzebruchGenerator_zero] using b.isPrimitive 0
    · simpa only [hirzebruchGenerator_one] using b.isPrimitive 1
    · simpa only [hirzebruchGenerator_two] using (b.isPrimitive 1).neg
    · rw [hirzebruchGenerator_three, isPrimitive_def]
      refine ⟨-(b.coord 0), ?_⟩
      simp [Basis.coord_apply]

/-- Every ray of Tau Ceti's Hirzebruch fan `Fan.hirzebruch b k hi` is one of its four named rays. -/
theorem hirzebruchRay_surjective (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    Function.Surjective (hirzebruchRay hi b k) := by
  intro ρ
  obtain ⟨S, -, hcone⟩ := (mem_hirzebruch_cones b k hi).mp ρ.toCone.property
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    exact Ray.toCone_ne_bot _ ρ (hcone.symm.trans (hirzebruchCone_empty b k (i := i)))
  obtain ⟨j, hj⟩ := hne
  have hle : hirzebruchCone b k i {j} ≤ ρ.toCone.val :=
    hcone ▸ hirzebruchCone_mono b k (Set.singleton_subset_iff.mpr hj)
  have hface := (Fan.hirzebruch b k hi).isFaceOf_of_le ρ.toCone.property
    (hirzebruchRay hi b k j).toCone.property (by simpa [hirzebruchRay_toCone_val] using hle)
  rw [ρ.toCone_eq_hull_primitiveGenerator] at hface
  have heq : (hirzebruchRay hi b k j).toCone.val = ρ.toCone.val := by
    rcases hface.eq_bot_or_eq_of_hull_singleton (i ρ.primitiveGenerator) with hbot | heq
    · exact (Ray.toCone_ne_bot _ (hirzebruchRay hi b k j) hbot).elim
    · exact heq.trans ρ.toCone_eq_hull_primitiveGenerator.symm
  exact ⟨j, Subtype.ext (Subtype.ext heq)⟩

/-- Equivalence identifying `Fin 4` with the four rays of `Fan.hirzebruch b k hi`. -/
noncomputable def hirzebruchRayEquiv (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    Fin 4 ≃ (Fan.hirzebruch b k hi).Ray :=
  Equiv.ofBijective (hirzebruchRay hi b k)
    ⟨hirzebruchRay_injective hi b k, hirzebruchRay_surjective b k hi⟩

@[simp]
theorem hirzebruchRayEquiv_apply (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i)
    (j : Fin 4) : hirzebruchRayEquiv b k hi j = hirzebruchRay hi b k j := (rfl)

/-- The primitive ray generators of Tau Ceti's Hirzebruch fan `Fan.hirzebruch` in the swapped
basis `b.reindex (Equiv.swap 0 1)` with parameter `-k` are `{b 0, b 1, -b 0, k • b 0 - b 1}`. -/
theorem hirzebruch_range_primitiveGenerator (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (k : ℤ) :
    let c := b.reindex (Equiv.swap 0 1)
    Set.range (Ray.primitiveGenerator (Phi := Fan.hirzebruch c (-k) hi)) =
      {b 0, b 1, -b 0, k • b 0 - b 1} := by
  intro c
  have hc0 : c 0 = b 1 := by simp [c]
  have hc1 : c 1 = b 0 := by simp [c]
  ext v
  constructor
  · rintro ⟨ρ, rfl⟩
    obtain ⟨j, rfl⟩ := hirzebruchRay_surjective c (-k) hi ρ
    rw [primitiveGenerator_hirzebruchRay]
    fin_cases j
    · simp [hirzebruchGenerator_zero, hc0]
    · simp [hirzebruchGenerator_one, hc1]
    · simp [hirzebruchGenerator_two, hc1]
    · simp [hirzebruchGenerator_three, hc0, hc1, sub_eq_add_neg, add_comm]
  · intro hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨hirzebruchRay hi c (-k) 1, by
        rw [primitiveGenerator_hirzebruchRay, hirzebruchGenerator_one, hc1]⟩
    · exact ⟨hirzebruchRay hi c (-k) 0, by
        rw [primitiveGenerator_hirzebruchRay, hirzebruchGenerator_zero, hc0]⟩
    · exact ⟨hirzebruchRay hi c (-k) 2, by
        rw [primitiveGenerator_hirzebruchRay, hirzebruchGenerator_two, hc1]⟩
    · exact ⟨hirzebruchRay hi c (-k) 3, by
        rw [primitiveGenerator_hirzebruchRay, hirzebruchGenerator_three, hc0, hc1, neg_smul,
          sub_neg_eq_add, sub_eq_add_neg, add_comm]⟩

/-- In a given rank-two lattice basis there is a unique complete regular fan with the
four Hirzebruch rays of index `n`. -/
theorem existsUnique_hirzebruch_fan (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (n : ℕ) :
    ∃! Φ : Fan i, Φ.IsRegular ∧ Φ.IsComplete ∧ Set.range (Ray.primitiveGenerator (Phi := Φ)) =
      {b 0, b 1, -b 0, (n : ℤ) • b 0 - b 1} := by
  let c := b.reindex (Equiv.swap 0 1)
  let Ψ := Fan.hirzebruch c (-(n : ℤ)) hi
  have hΨ : Ψ.IsRegular := isRegular_hirzebruch c (-(n : ℤ)) hi
  have hΨc : Ψ.IsComplete := isComplete_hirzebruch c (-(n : ℤ)) hi
  have hr : Set.range (Ray.primitiveGenerator (Phi := Ψ)) =
      {b 0, b 1, -b 0, (n : ℤ) • b 0 - b 1} :=
    hirzebruch_range_primitiveGenerator b hi (n : ℤ)
  exact ⟨Ψ, ⟨hΨ, hΨc, hr⟩, fun Ω hΩ ↦
    Ω.eq_of_range_primitiveGenerator_eq b hΩ.1 hΨ hΩ.2.1 hΨc (hΩ.2.2.trans hr.symm)⟩

end TauCeti.Toric.Fan
