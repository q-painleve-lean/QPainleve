/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Obstruction
import QPainleve.Data.ZMod.Units

/-!
# Resonance of the difference on homomorphisms between endpoint blocks

For equal slopes the obstruction depends only on the two endpoint parameters
and the integral weight. The choice of Bézout representatives and the offset
in the filtration do not enter the test.
-/

public section

open scoped LaurentSeries
open Matrix TauCeti.LaurentSeries

namespace QPainleve.EndpointBlock

variable {m n : ℕ} [NeZero m] [NeZero n]
  {a b ℓ r s t : ℤ}

section

variable {R : Type*} [CommSemiring R] (q τ σ : Rˣ)

local notation "T" => cyclicMatrixShift a b (weight τ a ℓ r : ZMod m → Rˣ)
  (weight σ b s t : ZMod n → Rˣ) q

/-- The twisted matrix shift acts on maps by conjugating with the two
semilinear Frobenius operators. -/
@[simp] theorem cyclicMatrixShift_mulVec_frobenius (X : Matrix (ZMod m) (ZMod n) R⸨X⸩)
    (x : ZMod n → R⸨X⸩) :
    (T X) *ᵥ frobenius n q σ b s t x = frobenius m q τ a ℓ r (X *ᵥ x) := by
  rw [frobenius_eq_mulVec, frobenius_eq_mulVec, mulVec_mulVec, cyclicMatrixShift_eq_curry,
    TauCeti.curryMatrixLinearEquiv_apply, of_curry_cyclicBlockShift_mul_cyclicMonomialMatrix,
    TauCeti.curryMatrixLinearEquiv_symm_apply, ← mulVec_mulVec]
  congr 1
  exact funext fun i ↦ ((rescale q).toRingEquiv.toRingHom.map_mulVec X x i).symm

end

variable {R : Type*} [CommRing R] (q τ σ : Rˣ)

local notation "T" => cyclicMatrixShift a b (weight τ a ℓ r : ZMod m → Rˣ)
  (weight σ b s t : ZMod n → Rˣ) q

variable (ha : (m : ℤ) * ℓ + a * r = 1) (hb : (n : ℤ) * s + b * t = 1)

include ha hb

/-- The multiplier after a full turn is computed by the endpoint parameters. -/
theorem fullProductCondition_weight_iff (c ν : ℚ) :
    FullProductCondition a b (weight τ a ℓ r : ZMod m → Rˣ)
      (weight σ b s t : ZMod n → Rˣ) q (c + (ν / n - ν / m)) ↔
      ((a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
        IsUnit (↑(q ^ d * τ) - (σ : R))) := by
  rw [fullProductCondition_offset_iff (ZMod.isUnit_intCast_of_bezout ha)
      (ZMod.isUnit_intCast_of_bezout hb),
    fullProductCondition_iff, prod_weight τ _ _ _ ha, prod_weight σ _ _ _ hb]
  refine imp_congr_right fun _ ↦ forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  refine (Units.isUnit_mul_units _ σ).symm.trans ?_
  rw [sub_mul, one_mul,
    ← Units.val_mul, mul_right_comm τ, mul_assoc, inv_mul_cancel, mul_one, mul_comm τ]

/-- A sharp criterion for the forward equation at any offset. In particular
it is the same at the two endpoint cutoffs ν = 0 and ν = 1. -/
theorem bijOn_sub_weight_iff (c ν : ℚ) :
    Set.BijOn (fun X ↦ X - T X)
      (cyclicMatrixLattice R R m n (c + (ν / n - ν / m)))
      (cyclicMatrixLattice R R m n
        (c + (ν / n - ν / m) + min 0 ((a : ℚ) / m - (b : ℚ) / n))) ↔
      ((a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
        IsUnit (↑(q ^ d * τ) - (σ : R))) :=
  (bijOn_sub_cyclicMatrixShift_iff (ZMod.isUnit_intCast_of_bezout ha)
    (ZMod.isUnit_intCast_of_bezout hb)).trans
    (fullProductCondition_weight_iff q τ σ ha hb c ν)

/-- For ordinary conjugation, the only obstruction at equal slope is the
failure of the two parameters to be separated over the coefficient ring. -/
theorem bijOn_sub_weight_one_iff (c ν : ℚ) :
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a b (weight τ a ℓ r : ZMod m → Rˣ)
      (weight σ b s t : ZMod n → Rˣ) 1 X)
      (cyclicMatrixLattice R R m n (c + (ν / n - ν / m)))
      (cyclicMatrixLattice R R m n
        (c + (ν / n - ν / m) + min 0 ((a : ℚ) / m - (b : ℚ) / n))) ↔
      ((a : ℚ) / m = (b : ℚ) / n → IsUnit ((τ : R) - (σ : R))) := by
  rw [bijOn_sub_weight_iff 1 τ σ ha hb]
  simp only [one_zpow, one_mul]
  exact imp_congr_right fun _ ↦ ⟨fun h ↦ h _ (Int.le_ceil _), fun h _ _ ↦ h⟩

omit hb in
/-- On a diagonal block, bijectivity at the smallest positive weight is
equivalent to separation of all positive powers from one. -/
theorem bijOn_sub_weight_self_iff :
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a a (weight τ a ℓ r : ZMod m → Rˣ)
      (weight τ a ℓ r : ZMod m → Rˣ) q X)
      (cyclicMatrixLattice R R m m (1 / (m : ℚ)))
      (cyclicMatrixLattice R R m m (1 / (m : ℚ))) ↔
      ∀ k : ℕ, 0 < k → IsUnit ((q : R) ^ k - 1) := by
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he := bijOn_sub_weight_iff q τ τ ha ha (1 / (m : ℚ)) 0
  simp only [sub_self, add_zero, min_self, true_implies, mul_one_div_cancel hm] at he
  refine he.trans ?_
  constructor
  · intro h k hk
    have hu := h k (by exact_mod_cast hk)
    rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, ← sub_one_mul,
      Units.isUnit_mul_units] at hu
    exact hu
  · intro h d hd
    have hd' : 1 ≤ d := by exact_mod_cast hd
    lift d to ℕ using (by omega)
    rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, ← sub_one_mul,
      Units.isUnit_mul_units]
    exact h _ (by omega)

/-- The reverse difference has the same obstruction, but loses the positive
part of the forward slope gap in its target cutoff. -/
theorem bijOn_symm_sub_weight_iff (c ν : ℚ) :
    Set.BijOn (fun X ↦ (T).symm X - X)
      (cyclicMatrixLattice R R m n (c + (ν / n - ν / m)))
      (cyclicMatrixLattice R R m n
        (c + (ν / n - ν / m) + min 0 ((b : ℚ) / n - (a : ℚ) / m))) ↔
      ((a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
        IsUnit (↑(q ^ d * τ) - (σ : R))) :=
  (bijOn_symm_sub_cyclicMatrixShift_iff (ZMod.isUnit_intCast_of_bezout ha)
    (ZMod.isUnit_intCast_of_bezout hb)).trans
    (fullProductCondition_weight_iff q τ σ ha hb c ν)

/-- At q = 1 the reverse difference tests separation of the two parameters
at equal slope, with the reverse cutoff at unequal slopes. -/
theorem bijOn_symm_sub_weight_one_iff (c ν : ℚ) :
    Set.BijOn (fun X ↦ (cyclicMatrixShift a b (weight τ a ℓ r : ZMod m → Rˣ)
      (weight σ b s t : ZMod n → Rˣ) 1).symm X - X)
      (cyclicMatrixLattice R R m n (c + (ν / n - ν / m)))
      (cyclicMatrixLattice R R m n
        (c + (ν / n - ν / m) + min 0 ((b : ℚ) / n - (a : ℚ) / m))) ↔
      ((a : ℚ) / m = (b : ℚ) / n → IsUnit ((τ : R) - (σ : R))) :=
  (bijOn_symm_sub_weight_iff 1 τ σ ha hb c ν).trans
    ((bijOn_sub_weight_iff 1 τ σ ha hb c ν).symm.trans (bijOn_sub_weight_one_iff τ σ ha hb c ν))

omit hb in
/-- The reverse diagonal difference is bijective on positive weights exactly
when every positive power of q is separated from one. -/
theorem bijOn_symm_sub_weight_self_iff :
    Set.BijOn (fun X ↦ (cyclicMatrixShift a a (weight τ a ℓ r : ZMod m → Rˣ)
      (weight τ a ℓ r : ZMod m → Rˣ) q).symm X - X)
      (cyclicMatrixLattice R R m m (1 / (m : ℚ)))
      (cyclicMatrixLattice R R m m (1 / (m : ℚ))) ↔
      ∀ k : ℕ, 0 < k → IsUnit ((q : R) ^ k - 1) := by
  have he := (bijOn_symm_sub_weight_iff q τ τ ha ha (1 / (m : ℚ)) 0).trans
    (bijOn_sub_weight_iff q τ τ ha ha (1 / (m : ℚ)) 0).symm
  simp only [sub_self, add_zero, min_self] at he
  exact he.trans (bijOn_sub_weight_self_iff q τ ha)

/-- A single nonresonance test starting at the input cutoff suffices for
a solution preserving every weight bound, including both endpoint offsets. -/
theorem existsUnique_solution_of_weight
    {Y : Matrix (ZMod m) (ZMod n) R⸨X⸩} {c ν : ℚ}
    (h : (a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
      IsUnit (↑(q ^ d * τ) - (σ : R)))
    (hy : Y ∈ cyclicMatrixLattice R R m n (c + (ν / n - ν / m))) :
    ∃! X, (T).symm X - X = Y ∧ X + Y - T (X + Y) = Y ∧
      ∀ d : ℚ, Y ∈ cyclicMatrixLattice R R m n d → X ∈ cyclicMatrixLattice R R m n d :=
  ((fullProductCondition_weight_iff q τ σ ha hb c ν).mpr h).existsUnique_solution_of_mem
    (ZMod.isUnit_intCast_of_bezout ha) (ZMod.isUnit_intCast_of_bezout hb) hy

end QPainleve.EndpointBlock
