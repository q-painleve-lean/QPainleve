/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.GaugeCorrection
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PositiveWeight

/-!
# Correcting a Laurent matrix gauge

A loss of precision depending on the pair of indices is encoded by changing the
entry weights in the target lattice. A uniform bound on the loss suffices even
when multiplication by the error mixes blocks with different slopes.
-/

public noncomputable section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
    [Archimedean Γ] {ι : Type*}
variable {S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]

/-- For entry weights given by differences of offsets, a bounded loss in the
target of the difference operator can be absorbed by an error of sufficiently
high weight. The corrected factor is invertible over the Laurent ring. -/
theorem existsUnique_weighted_gauge_correction (u : ι → Γ) (w : ι × ι → Γ)
    {b c : Γ} (hc : 0 < c) (hb : 0 ≤ b)
    (hw : ∀ i, u i.1 - u i.2 ≤ w i ∧ w i ≤ u i.1 - u i.2 + b)
    (T : Module.End S (Matrix ι ι S⸨X⸩)) {e : Matrix ι ι S⸨X⸩}
    (he : e ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) (c + b))
    (hT : ∀ d ≥ c, Set.BijOn (fun X ↦ X - T X)
      (weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) d)
      (weightedMatrixLattice S S w d)) :
    ∃! v, v ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) c ∧
      IsUnit (1 + v) ∧ 1 + v = (1 + e) * (1 + T v) := by
  let a (i : ι × ι) := u i.1 - u i.2
  have hf := isCompleteFiltration_weightedMatrixLattice (R := S) (V := S) hc a c
  have hg := isCompleteFiltration_weightedMatrixLattice (R := S) (V := S) hc w c
  have hle (d : Γ) : weightedMatrixLattice S S a d ≤ weightedMatrixLattice S S w d :=
    weightedMatrixLattice_le fun i ↦ sub_le_sub_left (hw i).1 _
  have he' : e ∈ weightedMatrixLattice S S w (c + ↑(0 : ℕ) * c) :=
    hle _ (weightedMatrixLattice_le (w := a) (c := c + b) (fun i ↦ by simp [hb]) he)
  suffices ∃! v, v ∈ weightedMatrixLattice S S a (c + ↑(0 : ℕ) * c) ∧
      IsUnit (1 + v) ∧ 1 + v = (1 + e) * (1 + T v) by simpa [a] using this
  refine hf.existsUnique_gauge_correction hg.antitone hg.eq_zero_of_forall_mem
    (fun n ↦ hle _) ?_
    (fun n ↦ hT _ (le_add_of_nonneg_right (by rw [← nsmul_eq_mul]; exact nsmul_nonneg hc.le _)))
    he' ?_
  · intro n x hx y hy
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact ⟨by rw [add_comm]; exact mul_mem_weightedMatrixLattice u u u hx hy,
      mul_mem_weightedMatrixLattice u u u hy hx⟩
  · intro n x hx
    have hx' : x ∈ weightedMatrixLattice S S a (c + n * c - b) :=
      weightedMatrixLattice_le (fun i ↦ by
        rw [sub_sub, add_comm b]
        exact sub_le_sub_left (hw i).2 _) hx
    apply hle
    have ht : c + (↑(n + 1) : Γ) * c = (c + b) + (c + n * c - b) := by
      rw [Nat.cast_succ, add_mul, one_mul]
      abel
    rw [ht]
    exact mul_mem_weightedMatrixLattice u u u he hx'

/-- For a single primitive block the nonresonance test on its allowed degrees
suffices, with no loss of precision. -/
theorem existsUnique_cyclic_gauge_correction {m : ℕ} [NeZero m] {a : ℤ}
    (ha : IsUnit (a : ZMod m)) (u : ZMod m → Sˣ) (q : Sˣ) {c : ℚ} (hc : 0 < c)
    (h : ∀ d : ℤ, (m : ℚ) * c ≤ d → IsUnit (↑(q ^ d) - (1 : S)))
    {e : Matrix (ZMod m) (ZMod m) S⸨X⸩} (he : e ∈ cyclicMatrixLattice S S m m c) :
    ∃! v, v ∈ cyclicMatrixLattice S S m m c ∧ IsUnit (1 + v) ∧
      1 + v = (1 + e) * (1 + cyclicMatrixShift a a u u q v) := by
  let f (i : ZMod m) : ℚ := i.val / (m : ℚ)
  have heq : (fun i : ZMod m × ZMod m ↦ f i.1 - f i.2) = cyclicWeight m m :=
    (funext (cyclicWeight_apply m m)).symm
  have hh (d : ℚ) (hd : c ≤ d) :=
    bijOn_sub_cyclicMatrixShift_of_isUnit ha u u q d fun k hk ↦ by
      simpa using h k ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)).trans hk)
  rw [cyclicMatrixLattice_eq_weightedMatrixLattice] at he
  have ht := existsUnique_weighted_gauge_correction f (cyclicWeight m m) hc
    (le_refl (0 : ℚ)) (fun i ↦ by simp [cyclicWeight_apply, f])
    (cyclicMatrixShift a a u u q).toLinearMap (e := e) (by rwa [heq, add_zero])
    (fun d hd ↦ by rw [heq, ← cyclicMatrixLattice_eq_weightedMatrixLattice]; exact hh d hd)
  rw [heq, ← cyclicMatrixLattice_eq_weightedMatrixLattice] at ht
  exact ht

end TauCeti.LaurentSeries
