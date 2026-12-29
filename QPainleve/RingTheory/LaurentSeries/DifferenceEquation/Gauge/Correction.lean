/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.FilteredPerturbation
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PositiveWeight
import QPainleve.LinearAlgebra.Submodule.ProjectedGauge
import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Multiplication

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
variable {S : Type*} [Fintype ι] [DecidableEq ι]

/-- For entry weights given by differences of offsets, a bounded loss in the
target of the projected difference operator can be absorbed by an error
of sufficiently high weight. Both resulting factors are units. -/
theorem existsUnique_weighted_projected_gauge_correction [Ring S]
    (u : ι → Γ) (w : ι × ι → Γ)
    {b c : Γ} (hc : 0 < c)
    (hw : ∀ i, u i.1 - u i.2 ≤ w i ∧ w i ≤ u i.1 - u i.2 + b)
    (P T : Matrix ι ι S⸨X⸩ →+ Matrix ι ι S⸨X⸩) {e : Matrix ι ι S⸨X⸩}
    (he : e ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) (c + b))
    (hP : ∀ d ≥ c, Set.MapsTo P (weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) d)
      (weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) d))
    (hid : ∀ X ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) c, P (P X) = P X)
    (hT : ∀ d ≥ c, Set.BijOn (fun X ↦ X - T (P X))
      (weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) d)
      (weightedMatrixLattice S S w d)) :
    ∃! p : Matrix ι ι S⸨X⸩ × Matrix ι ι S⸨X⸩,
      p.1 ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) c ∧
      p.2 ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) c ∧
      P p.1 = p.1 ∧ P p.2 = 0 ∧
      IsUnit (1 + p.1) ∧ IsUnit (1 + p.2) ∧
      (1 + p.1) * (1 + p.2) = (1 + e) * (1 + T p.1) := by
  let a (i : ι × ι) := u i.1 - u i.2
  have hf := isCompleteFiltration_weightedMatrixLattice (R := S) (V := S) hc a c
  have hle (d : Γ) : weightedMatrixLattice S S a d ≤ weightedMatrixLattice S S w d :=
    weightedMatrixLattice_le fun i ↦ sub_le_sub_left (hw i).1 _
  have he' : e ∈ weightedMatrixLattice S S w (c + ↑(0 : ℕ) * c) :=
    weightedMatrixLattice_le (w := a) (c := c + b) (fun i ↦ by
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (sub_le_sub_left (hw i).1 _).trans (sub_le_sub_right
        (le_add_of_nonneg_right (by simpa using (hw i).1.trans (hw i).2)) _)) he
  have hd (n : ℕ) : c ≤ c + n * c :=
    le_add_of_nonneg_right (by rw [← nsmul_eq_mul]; exact nsmul_nonneg hc.le _)
  have hl (n : ℕ) (x : Matrix ι ι S⸨X⸩) (hx : x ∈ weightedMatrixLattice S S w (c + n * c)) :
      e * x ∈ weightedMatrixLattice S S w (c + ↑(n + 1) * c) := by
    apply hle
    refine mul_mem_weightedMatrixLattice he hx fun i j t ↦ ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add le_rfl (sub_le_sub_left (hw (t, j)).2 _))
    exact le_of_eq (by unfold a; abel)
  have hm (n : ℕ) (x : Matrix ι ι S⸨X⸩)
      (hx : x ∈ weightedMatrixLattice S S a (c + ↑(0 : ℕ) * c))
      (y : Matrix ι ι S⸨X⸩) (hy : y ∈ weightedMatrixLattice S S a (c + n * c)) :
      x * y ∈ weightedMatrixLattice S S a (c + ↑(n + 1) * c) ∧
        y * x ∈ weightedMatrixLattice S S a (c + ↑(n + 1) * c) := by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact ⟨by rw [add_comm _ c]; exact mul_mem_weightedMatrixLattice_sub hx hy,
      mul_mem_weightedMatrixLattice_sub hy hx⟩
  simpa only [Nat.cast_zero, zero_mul, add_zero] using
    hf.existsUnique_projected_gauge_correction (T := T) (P := P)
      (fun n ↦ hle _) (fun n x hx y hy ↦ (hm n x hx y hy).1)
      (fun n x hx y hy ↦ (hm n y hy x hx).2) (fun n ↦ hP _ (hd n)) (by simpa [a] using hid)
      (fun n ↦ hT _ (hd n)) he' hl

/-- For entry weights given by differences of offsets, a bounded loss in the
target of the difference operator can be absorbed by an error of sufficiently
high weight. The corrected factor is invertible over the Laurent ring. -/
theorem existsUnique_weighted_gauge_correction [Ring S]
    (u : ι → Γ) (w : ι × ι → Γ)
    {b c : Γ} (hc : 0 < c)
    (hw : ∀ i, u i.1 - u i.2 ≤ w i ∧ w i ≤ u i.1 - u i.2 + b)
    (T : Matrix ι ι S⸨X⸩ →+ Matrix ι ι S⸨X⸩) {e : Matrix ι ι S⸨X⸩}
    (he : e ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) (c + b))
    (hT : ∀ d ≥ c, Set.BijOn (fun X ↦ X - T X)
      (weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) d)
      (weightedMatrixLattice S S w d)) :
    ∃! v, v ∈ weightedMatrixLattice S S (fun i ↦ u i.1 - u i.2) c ∧
      IsUnit (1 + v) ∧ 1 + v = (1 + e) * (1 + T v) := by
  obtain ⟨⟨v, z⟩, ⟨hv, _, _, hz, hu, _, heq⟩, huniq⟩ :=
    existsUnique_weighted_projected_gauge_correction u w hc hw (AddMonoidHom.id _) T he
      (fun _ _ _ hx ↦ hx) (fun _ _ ↦ rfl) hT
  change z = 0 at hz
  subst z
  refine ⟨v, ⟨hv, hu, by simpa using heq⟩, ?_⟩
  rintro z ⟨hz, hu', he'⟩
  exact congrArg Prod.fst (huniq (z, 0)
    ⟨hz, Submodule.zero_mem _, rfl, rfl, hu', by simp, by simpa using he'⟩)

/-- For a single primitive block the nonresonance test on its allowed degrees
suffices, with no loss of precision. -/
theorem existsUnique_cyclic_gauge_correction [CommRing S] {m : ℕ} [NeZero m] {a : ℤ}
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
    (b := 0) (fun i ↦ by simp [cyclicWeight_apply, f])
    (cyclicMatrixShift a a u u q).toLinearMap.toAddMonoidHom (e := e) (by rwa [heq, add_zero])
    (fun d hd ↦ by rw [heq, ← cyclicMatrixLattice_eq_weightedMatrixLattice]; exact hh d hd)
  rw [heq, ← cyclicMatrixLattice_eq_weightedMatrixLattice] at ht
  exact ht

end TauCeti.LaurentSeries
