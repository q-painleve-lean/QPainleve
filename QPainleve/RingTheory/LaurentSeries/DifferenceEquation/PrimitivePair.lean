/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PositiveWeight
import QPainleve.Data.ZMod.Units
import QPainleve.Data.Set.Function

/-!
# Twisted differences for pairs of primitive cyclic blocks

The slope decides whether a nonresonance test is needed. The two offsets used
for endpoint weights give nested cutoffs on each rectangular block.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {m n : ℕ} [NeZero m] [NeZero n] {a b : ℤ}
  {u : ZMod m → Rˣ} {v : ZMod n → Rˣ} {q : Rˣ} {c : ℚ}

/-- Test the full products of the two blocks at equal slope. For primitive
shifts each block has one orbit, so this is the nonresonance test. For a
shift with multiple orbits the product does not detect individual resonances. -/
def FullProductCondition (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ) : Prop :=
  (a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
    IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R))

theorem fullProductCondition_iff : FullProductCondition a b u v q c ↔
    ((a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
      IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R))) := by rfl

theorem FullProductCondition.of_ne (h : (a : ℚ) / m ≠ (b : ℚ) / n) :
    FullProductCondition a b u v q c := fun he ↦ (h he).elim

theorem FullProductCondition.mono (h : FullProductCondition a b u v q c) {d : ℚ} (hd : c ≤ d) :
    FullProductCondition a b u v q d :=
  fun he k hk ↦ h he k ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)).trans hk)

variable (ha : IsUnit (a : ZMod m)) (hb : IsUnit (b : ZMod n))

include ha hb

/-- Shifting the weight convention does not change the nonresonance test:
equal primitive slopes force equal denominators. -/
theorem fullProductCondition_offset_iff (ν : ℚ) :
    FullProductCondition a b u v q (c + (ν / n - ν / m)) ↔ FullProductCondition a b u v q c := by
  by_cases he : (a : ℚ) / m = (b : ℚ) / n
  · obtain ⟨rfl, rfl⟩ := ZMod.eq_of_div_eq_of_isUnit ha hb he
    simp
  · simp [FullProductCondition, he]

/-- For either weight convention, the difference loses exactly the negative
part of the slope gap in the target lattice. -/
theorem FullProductCondition.bijOn_sub (h : FullProductCondition a b u v q c) :
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a b u v q X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) := by
  by_cases he : (a : ℚ) / m = (b : ℚ) / n
  · obtain ⟨rfl, rfl⟩ := ZMod.eq_of_div_eq_of_isUnit ha hb he
    simpa using bijOn_sub_cyclicMatrixShift_of_isUnit ha u v q c (h he)
  · simpa only [cyclicMatrixShift_apply] using
      bijOn_sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv a b u v q he c

/-- For the inverse twist the direction of the slope gap is reversed. -/
theorem FullProductCondition.bijOn_symm_sub (h : FullProductCondition a b u v q c) :
    Set.BijOn (fun X ↦ (cyclicMatrixShift a b u v q).symm X - X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((b : ℚ) / n - (a : ℚ) / m))) := by
  by_cases he : (a : ℚ) / m = (b : ℚ) / n
  · obtain ⟨rfl, rfl⟩ := ZMod.eq_of_div_eq_of_isUnit ha hb he
    simpa using bijOn_symm_sub_cyclicMatrixShift_of_isUnit ha u v q c (h he)
  · exact bijOn_symm_sub_cyclicMatrixShift_of_ne a b u v q he _

/-- For input at the target cutoff of the reverse difference, the unique
solution has weight at least c. Adding the input gives a solution of the
forward equation. -/
theorem FullProductCondition.exists_solution (h : FullProductCondition a b u v q c)
    {Y : Matrix (ZMod m) (ZMod n) R⸨X⸩}
    (hy : Y ∈ cyclicMatrixLattice R R m n
      (c + min 0 ((b : ℚ) / n - (a : ℚ) / m))) :
    let T := cyclicMatrixShift a b u v q
    ∃! X, X ∈ cyclicMatrixLattice R R m n c ∧
      T.symm X - X = Y ∧ X + Y - T (X + Y) = Y := by
  intro T
  have ht := h.bijOn_symm_sub ha hb
  obtain ⟨X, hx, he⟩ := ht.surjOn hy
  refine ⟨X, ⟨hx, he, ?_⟩, fun Z hz ↦ ht.injOn hz.1 hx (hz.2.1.trans he.symm)⟩
  have he' : X + Y = T.symm X := by rw [← he]; exact add_sub_cancel _ _
  rw [he', T.apply_symm_apply]
  exact he

/-- If the product test holds at one cutoff containing the input, the unique
solution at that cutoff belongs to every lattice containing the input. -/
theorem FullProductCondition.existsUnique_solution_of_mem (h : FullProductCondition a b u v q c)
    {Y : Matrix (ZMod m) (ZMod n) R⸨X⸩} (hy : Y ∈ cyclicMatrixLattice R R m n c) :
    let T := cyclicMatrixShift a b u v q
    ∃! X, T.symm X - X = Y ∧ X + Y - T (X + Y) = Y ∧
      ∀ d : ℚ, Y ∈ cyclicMatrixLattice R R m n d → X ∈ cyclicMatrixLattice R R m n d := by
  intro T
  have solve {d : ℚ} (hd : c ≤ d) (hY : Y ∈ cyclicMatrixLattice R R m n d) :=
    (h.mono hd).exists_solution ha hb (cyclicMatrixLattice_antitone R
      (add_le_of_nonpos_right (min_le_left _ _)) hY)
  obtain ⟨X, ⟨hx, he, hf⟩, huniq⟩ := solve le_rfl hy
  refine ⟨X, ⟨he, hf, ?_⟩, fun Z hz ↦ huniq Z ⟨hz.2.2 c hy, hz.1, hz.2.1⟩⟩
  intro d hd
  have hm : Y ∈ cyclicMatrixLattice R R m n (max c d) :=
    (max_choice c d).elim (fun e ↦ e.symm ▸ hy) (fun e ↦ e.symm ▸ hd)
  obtain ⟨Z, ⟨hz, he', _⟩, _⟩ := solve (le_max_left _ _) hm
  have heq := (((h.mono (le_max_left c d)).bijOn_symm_sub ha hb).injOn).eq_of_antitone
    (f := fun W ↦ T.symm W - W) (x := Z) (y := X)
    (L := fun k ↦ cyclicMatrixLattice R R m n k) (h.bijOn_symm_sub ha hb).injOn
    (fun _ _ hle ↦ cyclicMatrixLattice_antitone R hle) hz hx (he'.trans he.symm)
  exact heq ▸ cyclicMatrixLattice_antitone R (le_max_right _ _) hz

end TauCeti.LaurentSeries
