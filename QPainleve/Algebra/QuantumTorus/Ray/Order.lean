/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import TauCeti.Algebra.Module.Primitive.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise

/-! # The order of the steps of an equivariant filtration on a primitive ray -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus.IsRayEquivariant

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R A M : Type*} [CommSemiring R] {q : Rˣ}
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] {a : OrientedTorus o h q →ₐ[R] A} {v : N}
    {P : ℤ → Submodule R M} (he : IsRayEquivariant a v P) (hu : IsPrimitive v)

include he hu

/-- Translating by a character of any prescribed degree preserves and
reflects inclusion. -/
theorem le_iff_add (k l n : ℤ) : P k ≤ P l ↔ P (k + n) ≤ P (l + n) := by
  obtain ⟨m, hm⟩ := isPrimitive_def.mp hu
  have hv : (n • m) v = n := by simp [hm]
  have hs := (isRayEquivariant_def _ _ _).mp he (n • m)
  have hi := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd (n • m))).map a
  rw [← hv, ← hs k, ← hs l]
  conv_rhs =>
    rw [← SetLike.coe_subset_coe, Submodule.coe_pointwise_smul, Submodule.coe_pointwise_smul,
      (hi.isSMulRegular M).smul_set_subset_smul_set_iff, SetLike.coe_subset_coe]

variable (ha : Antitone P)

include ha

/-- The order on steps is the reverse integer order unless the initial
grade vanishes, in which case every step is equal. -/
theorem le_iff (k l : ℤ) : P k ≤ P l ↔ (P 0 ≠ P 1 → l ≤ k) := by
  have hs (n : ℤ) : P 0 ≤ P 1 ↔ P n ≤ P (n + 1) := by
    rw [add_comm n 1]
    simpa only [zero_add] using he.le_iff_add hu 0 1 n
  constructor
  · intro h hne
    by_contra! hlt
    exact hne (le_antisymm ((hs k).mpr (h.trans (ha (by omega)))) (ha zero_le_one))
  · intro h
    by_cases hle : l ≤ k
    · exact ha hle
    have heq : P 0 = P 1 := by by_contra hn; exact hle (h hn)
    exact monotone_int_of_le_succ (f := P) (fun n ↦ (hs n).mp heq.le) (le_of_not_ge hle)

/-- Strict decrease is detected on the first pair of steps. -/
theorem strictAnti_iff : StrictAnti P ↔ P 0 ≠ P 1 := by
  refine ⟨fun h ↦ (h zero_lt_one).ne', fun hn i j hij ↦ ?_⟩
  exact lt_of_le_not_ge (ha hij.le) fun h ↦ hij.not_ge ((he.le_iff hu ha i j).mp h hn)

end QPainleve.IntegralTorus.IsRayEquivariant
