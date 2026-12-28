/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Rank
import QPainleve.Order.Int

/-! # The index condition on a system of decreasing filtrations

The condition is witnessed by an epic diagonal at one common lower bound.
The index can have either sign. No assertion about local freeness of a kernel
at a non-epic bound enters the definition.
-/

public section

open CategoryTheory CategoryTheory.Subobject CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]

/-- At some common bound `-n` the diagonal is epic and its kernel is a bundle
of rank `e + n ∑ dᵢ`. The bound is global on the given base. -/
def HasDiagonalIndex (P : I → ℤ → Subobject M) (d : I → ℕ) (e : ℤ) : Prop :=
  ∃ n r : ℕ, HasDiagonalRank (fun i ↦ P i (-(n : ℤ))) r ∧
    (r : ℤ) = e + n * ∑ i, (d i : ℤ)

variable {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

theorem hasDiagonalIndex_iff :
    HasDiagonalIndex P d e ↔ ∃ n r : ℕ, HasDiagonalRank (fun i ↦ P i (-(n : ℤ))) r ∧
      (r : ℤ) = e + n * ∑ i, (d i : ℤ) := by rfl

/-- Any flat base change preserves a witness to the index condition. -/
theorem HasDiagonalIndex.pullback {T : Scheme.{u}} (h : HasDiagonalIndex P d e)
    (g : T ⟶ Y) [Flat g] :
    HasDiagonalIndex (fun i n ↦ pulled g (P i n)) d e := by
  obtain ⟨n, r, hr, he⟩ := hasDiagonalIndex_iff.mp h
  exact hasDiagonalIndex_iff.mpr ⟨n, r, hr.baseChange g (by infer_instance), he⟩

/-- Lowering a cut increases the kernel rank by the rank of the interval
bundle. Equivalently, the signed difference for a presentation at `c` is
independent of which lower cut `l` was used. -/
theorem interval_index (d : I → ℕ) {l c : I → ℤ} (h : l ≤ c) (e : ℤ) :
    e - (∑ i, c i * (d i : ℤ)) + ↑(∑ i, (c i - l i).toNat * d i) =
      e - ∑ i, l i * (d i : ℤ) := by
  suffices (∑ i, c i * (d i : ℤ)) - ↑(∑ i, (c i - l i).toNat * d i) =
      ∑ i, l i * (d i : ℤ) by omega
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (sub_nonneg.mpr (h i)), sub_mul, sub_sub_cancel]

include ha hg

/-- An epic cut of the expected rank may be used in place of a uniform bound. -/
theorem hasDiagonalIndex_of_cut (c : I → ℤ) {r : ℕ}
    (hc : HasDiagonalRank (fun i ↦ P i (c i)) r)
    (hr : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) : HasDiagonalIndex P d e := by
  obtain ⟨n, hn⟩ := Int.exists_uniform_lower c
  refine ⟨n, _, hc.lower ha hn (d := d) (fun i j _ ↦ hg i j), ?_⟩
  rw [Nat.cast_add, hr, interval_index d hn]
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add]

/-- A witness works at all sufficiently low *independent* bounds, with the
predicted rank, not just along the diagonal sequence of uniform bounds. -/
theorem HasDiagonalIndex.exists_lower (h : HasDiagonalIndex P d e) :
    ∃ n : ℕ, ∀ l : I → ℤ, l ≤ (fun _ ↦ -(n : ℤ)) →
      ∃ r : ℕ, HasDiagonalRank (fun i ↦ P i (l i)) r ∧
        (r : ℤ) = e - ∑ i, l i * (d i : ℤ) := by
  obtain ⟨n, r, hc, hr⟩ := h
  refine ⟨n, fun l hl ↦ ⟨_, hc.lower ha hl (d := d) (fun i j _ ↦ hg i j), ?_⟩⟩
  rw [Nat.cast_add, ← interval_index d hl]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add, hr]

/-- Every larger natural number is an admissible witness, with the
corresponding rank. -/
theorem HasDiagonalIndex.eventually_uniform (h : HasDiagonalIndex P d e) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      ∃ r : ℕ, HasDiagonalRank (fun i ↦ P i (-(m : ℤ))) r ∧
        (r : ℤ) = e + m * ∑ i, (d i : ℤ) := by
  obtain ⟨n, hn⟩ := h.exists_lower ha hg
  refine ⟨n, fun m hm ↦ ?_⟩
  simpa only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add] using
    hn (fun _ ↦ -(m : ℤ)) (fun _ ↦ neg_le_neg (Int.ofNat_le.mpr hm))

/-- The expected index is determined by the filtrations and the grade
ranks when the base has a point. Compare any two witnesses further down. -/
theorem HasDiagonalIndex.unique [Nonempty Y] {e' : ℤ}
    (h : HasDiagonalIndex P d e) (h' : HasDiagonalIndex P d e') : e = e' := by
  obtain ⟨n, hn⟩ := h.eventually_uniform ha hg
  obtain ⟨m, hm⟩ := h'.eventually_uniform ha hg
  obtain ⟨r, hr, er⟩ := hn _ (le_max_left n m)
  obtain ⟨s, hs, es⟩ := hm _ (le_max_right n m)
  obtain ⟨x⟩ := ‹Nonempty Y›
  have hrs : r = s :=
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
      (isVectorBundleOfRank_iff.mp hr.rank).choose_spec x).symm.trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
        (isVectorBundleOfRank_iff.mp hs.rank).choose_spec x)
  omega

/-- At every requested cut, the restriction from any sufficiently low cut
is a map between bundles of the asserted rank difference. Its
kernel and cokernel are identified by `intervalRestrictionKernelIso` and
`intervalRestrictionCokernelIso`; neither of these objects has to be a bundle. -/
theorem HasDiagonalIndex.exists_interval (h : HasDiagonalIndex P d e) (c : I → ℤ) :
    ∃ n : ℕ, ∀ (l : I → ℤ) (hl : l ≤ c), l ≤ (fun _ ↦ -(n : ℤ)) → ∃ r s : ℕ,
      HasDiagonalRank (fun i ↦ P i (l i)) r ∧
      isVectorBundleOfRank Y s (∏ᶜ fun i ↦ cokernel (ofLE _ _ (ha i (hl i)))) ∧
      (r : ℤ) - s = e - ∑ i, c i * (d i : ℤ) := by
  obtain ⟨n, hn⟩ := h.exists_lower ha hg
  refine ⟨n, fun l hl hlow ↦ ?_⟩
  obtain ⟨r, hr, er⟩ := hn l hlow
  refine ⟨r, _, hr, interval_product_rank ha hl (d := d) (fun i j _ ↦ hg i j), ?_⟩
  rw [er, ← interval_index d hl, add_sub_cancel_right]

end AlgebraicGeometry.Scheme.Modules.Filtration
