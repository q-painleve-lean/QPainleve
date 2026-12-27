/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.OrbitShift
public import QPainleve.GroupTheory.GroupAction.OrbitModification
import TauCeti.RingTheory.Length.Free

/-!
# Lattice modification on a finite-position orbit

Index the sites by `q^i ξ` and use the chart pulled back to `ξ` by `F^i`. For a single
jump at the edge out of site zero, modifying the lattice by an integer `h` amounts
to translating these coordinates by `a h`, with `a` the signed vertical direction.

Compute the local contribution to fibre degree using the quotient dimension at
the single exceptional edge. The sign of the edge also appears in the translation
distance and cancels in the degree formula.
-/

public section

open scoped Pointwise

namespace QPainleve.FiniteOrbit

open MulAction

variable {K V G : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Group G]
    [DistribMulAction G V] [SMulCommClass G K V]

/-- At a signed finite site `a = ±1`, suppose the indicated quotient has dimension
`w` in the coefficient field. The modified-minus-old index is `-h w` in both cases.
In applications the quotient is the fibre of a locally free rank-`w` module. -/
theorem finsum_lengthIndex_eq_neg_mul {F : G} {L : ℤ → Submodule K V}
    (hj : HasJumpAt F L 0) {a : ℤ} {w : ℕ}
    (hw : (a = 1 ∧ F • L 1 ≤ L 0 ∧
        Module.finrank K (L 0 ⧸ (F • L 1).comap (L 0).subtype) = w) ∨
      (a = -1 ∧ L 0 ≤ F • L 1 ∧
        Module.finrank K ((F • L 1 : Submodule K V) ⧸ (L 0).comap (F • L 1).subtype) = w))
    (h : ℤ) :
    ∑ᶠ i, (orbitShift F (a * h) L i).lengthIndex (L i) = -h * w := by
  rw [hj.finsum_lengthIndex_shift, zero_add]
  rcases hw with ⟨rfl, hle, hw⟩ | ⟨rfl, hle, hw⟩
  · rw [← Submodule.neg_lengthIndex, Submodule.lengthIndex_of_le hle,
      Module.toNat_length_eq_finrank, hw, one_mul, mul_neg, neg_mul]
  · rw [Submodule.lengthIndex_of_le hle, Module.toNat_length_eq_finrank, hw, neg_one_mul]

/-- Over any finite family of disjoint orbits the total signed contribution is
`-h · w`. The hypotheses record the signed old-minus-new index at each edge and
the two possible signs of the primitive finite directions. -/
theorem sum_finsum_lengthIndex_eq_neg_dot {ι H X R M : Type*} [Fintype ι] [Group H]
    [MulAction H X] [Ring R] [AddCommGroup M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] {q : H} {ξ : ι → X}
    (hinj : Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1))
    (F : ι → G) (L : X → Submodule R M) (a h : ι → ℤ) (w : ι → ℕ)
    (hj : ∀ j, HasJumpAt (F j) (fun i : ℤ ↦ L (q ^ i • ξ j)) 0)
    (ha : ∀ j, a j * a j = 1)
    (hw : ∀ j, (L (ξ j)).lengthIndex (F j • L (q • ξ j)) = a j * w j) :
    ∑ j, ∑ᶠ i : ℤ, (orbitModification q ξ F (fun k ↦ a k * h k) L (q ^ i • ξ j)).lengthIndex
      (L (q ^ i • ξ j)) = -(∑ j, h j * (w j : ℤ)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi := (hj j).finsum_lengthIndex_shift (a j * h j)
  simp only [orbitModification_apply _ _ _ hinj]
  refine hi.trans ?_
  rw [zero_add, zpow_zero, one_smul, zpow_one, ← Submodule.neg_lengthIndex, hw j, mul_neg,
    ← mul_assoc, mul_right_comm (a j), ha j, one_mul]

end QPainleve.FiniteOrbit
