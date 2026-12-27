/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise.Transport
public import QPainleve.GroupTheory.GroupAction.OrbitJump
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Submodule families with one jump

Translate a submodule family whose neighbouring terms are identified by a group
action except at a single integer edge. The subquotients move by linear equivalences,
and the signed length indices sum to the shift times the jump index. We take
submodule images when extending scalars, allowing non-flat coefficient algebras.
-/

public noncomputable section

open scoped Pointwise

namespace MulAction

section Index

variable {R M G : Type*} [Ring R] [AddCommGroup M] [Module R M] [Group G]
    [DistribMulAction G M] [SMulCommClass G R M]

/-- A common linear transport preserves the signed submodule index. -/
theorem _root_.Submodule.lengthIndex_smul (g : G) (U V : Submodule R M) :
    (g • U).lengthIndex (g • V) = U.lengthIndex V :=
  Submodule.lengthIndex_map (f := DistribSMul.toLinearMap R M g) (MulAction.injective g) U V

/-- Recentring carries the quotient of the current lattice by its intersection with
the transported next lattice to the corresponding quotient at the new jump. -/
def orbitShiftQuotientEquiv (F : G) (L : ℤ → Submodule R M) (d s : ℤ) :
    (L s ⧸ (F • L (s + 1)).comap (L s).subtype) ≃ₗ[R]
      ((orbitShift F d L (s - d) : Submodule R M) ⧸ (F • orbitShift F d L (s - d + 1)).comap
        (orbitShift F d L (s - d)).subtype) :=
  (Submodule.smulSubquotientEquiv (F ^ d) (L s) (F • L (s + 1))).trans
    (Submodule.subquotientEquivOfEq _ _ _ _ (by rw [← smul_orbitShift_sub_add_one])
      (by rw [orbitShift, sub_add_cancel]))

/-- For the opposite sign, transport identifies the reverse quotient of the
transported next lattice by its intersection with the current one. -/
def orbitShiftReverseQuotientEquiv (F : G) (L : ℤ → Submodule R M) (d s : ℤ) :
    ((F • L (s + 1) : Submodule R M) ⧸ (L s).comap (F • L (s + 1)).subtype) ≃ₗ[R]
      ((F • orbitShift F d L (s - d + 1) : Submodule R M) ⧸
        (orbitShift F d L (s - d)).comap (F • orbitShift F d L (s - d + 1)).subtype) :=
  (Submodule.smulSubquotientEquiv (F ^ d) (F • L (s + 1)) (L s)).trans
    (Submodule.subquotientEquivOfEq _ _ _ _ (by rw [orbitShift, sub_add_cancel])
      (by rw [← smul_orbitShift_sub_add_one]))

namespace HasJumpAt

variable {F : G} {L : ℤ → Submodule R M} {s : ℤ} (h : HasJumpAt F L s)

include h

/-- At each site crossed by a positive translation, the degree contribution equals the
signed index across the jump, evaluated in the chart at the jump. -/
theorem lengthIndex_shift_of_le {i d : ℤ} (hi : i ≤ s) (hi' : s < i + d) :
    (orbitShift F d L i).lengthIndex (L i) = (F • L (s + 1)).lengthIndex (L s) := by
  rw [← Submodule.lengthIndex_smul (F ^ i), ← Submodule.lengthIndex_smul (F ^ s) (F • L (s + 1)),
    ← mul_smul, ← zpow_add_one]
  change (orbitTransport F (orbitShift F d L) i).lengthIndex (orbitTransport F L i) =
    (orbitTransport F L (s + 1)).lengthIndex (orbitTransport F L s)
  rw [orbitTransport_orbitShift, h.transport_eq_of_lt hi', h.transport_eq_of_le hi]

/-- At each site crossed by a negative translation the two sides exchange roles. -/
theorem lengthIndex_shift_of_lt {i d : ℤ} (hi : s < i) (hi' : i + d ≤ s) :
    (orbitShift F d L i).lengthIndex (L i) = -(F • L (s + 1)).lengthIndex (L s) := by
  rw [← Submodule.lengthIndex_smul (F ^ i), ← Submodule.lengthIndex_smul (F ^ s) (F • L (s + 1)),
    ← mul_smul, ← zpow_add_one]
  change (orbitTransport F (orbitShift F d L) i).lengthIndex (orbitTransport F L i) =
    -(orbitTransport F L (s + 1)).lengthIndex (orbitTransport F L s)
  rw [orbitTransport_orbitShift, h.transport_eq_of_le hi', h.transport_eq_of_lt hi,
    Submodule.neg_lengthIndex]

/-- The sum of the changes of length index is the displacement times the index
across the jump. Every summand outside a finite interval vanishes. -/
theorem finsum_lengthIndex_shift (d : ℤ) :
    ∑ᶠ i, (orbitShift F d L i).lengthIndex (L i) =
      d * (F • L (s + 1)).lengthIndex (L s) := by
  rw [finsum_eq_sum_of_support_subset _
    (s := Finset.Ioc (min s (s - d)) (max s (s - d))) ?_]
  · rcases le_total 0 d with hd | hd
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
      rw [Finset.sum_congr rfl
        (fun i hi ↦ h.lengthIndex_shift_of_le (d := d) (i := i)
          (Finset.mem_Ioc.mp hi).2 (by rw [Finset.mem_Ioc] at hi; omega))]
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ioc_of_le _ _ (by omega), sub_sub_cancel]
    · rw [min_eq_left (by omega), max_eq_right (by omega)]
      rw [Finset.sum_congr rfl
        (fun i hi ↦ h.lengthIndex_shift_of_lt (d := d) (i := i)
          (Finset.mem_Ioc.mp hi).1 (by rw [Finset.mem_Ioc] at hi; omega))]
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ioc_of_le _ _ (by omega),
        sub_right_comm, sub_self, zero_sub, neg_mul_neg]
  · rw [Function.support_subset_iff]
    intro i hi
    by_contra hn
    rw [h.shift_eq_of_notMem d hn, Submodule.lengthIndex_self] at hi
    exact hi rfl

end HasJumpAt

end Index

section BaseChange

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] (F : M ≃ₗ[R] M) (L : ℤ → Submodule R M)

/-- Extending each lattice as a submodule in the scalar extension commutes with shifting
the orbit, with the original linear transport extended to the new coefficients. -/
theorem orbitShift_baseChange (d : ℤ) (i : ℤ) :
    (orbitShift F d L i).baseChange S =
      orbitShift (F.baseChange R S M M) d (fun j ↦ (L j).baseChange S) i := by
  rw [orbitShift, orbitShift, ← LinearEquiv.baseChange_zpow,
    Submodule.baseChange_linearEquiv_smul]

/-- The extension of a family of lattices still has a single jump at the same edge.
This assertion concerns the submodule images, even if scalar extension loses injectivity. -/
theorem HasJumpAt.baseChange {F : M ≃ₗ[R] M} {L : ℤ → Submodule R M} {s : ℤ}
    (h : HasJumpAt F L s) :
    HasJumpAt (F.baseChange R S M M) (fun j ↦ (L j).baseChange S) s :=
  h.map (fun N ↦ N.baseChange S) (Submodule.baseChange_linearEquiv_smul S F)

end BaseChange

end MulAction
