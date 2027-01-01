/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
public import QPainleve.RingTheory.PowerSeries.Rank
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Rank of a cyclic factor

A full turn of the lattice chain removes each graded piece exactly
`m` times, regardless of the initial step. This computes the rank on
the formal disc and on its punctured complement from the flag alone.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open TauCeti.LaurentSeries TauCeti Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [IsScalarTower R R⸨X⸩ M]

open Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (D : CyclicEndFlag p F m a t d L)

/-- One period on the projective chain multiplies each step by the
formal coordinate. -/
theorem lattice_add_period (k : ℤ) (j : Fin (r + 1)) :
    (D.lattice (k + m) j).toSubmodule = (PowerSeries.X : R⟦X⟧) • (D.lattice k j).toSubmodule := by
  have he := D.translate k j 1 0
  rw [zpow_one, zpow_zero, mul_one, mul_one, mul_zero, add_zero] at he
  apply SetLike.coe_injective
  have hs := congrArg (fun U : Submodule R M ↦ (U : Set M)) he.symm
  change _ = (coordinate R M) '' ((D.lattice k j).toSubmodule : Set M) at hs
  rw [show ⇑(coordinate R M) = fun x ↦ (PowerSeries.X : R⟦X⟧) • x from
    funext (coordinate_apply (R := R))] at hs
  exact hs

/-- Each complete period, starting from any step, has coefficient rank
`m * ∑ i, d i`. The two partial flags at its ends are complementary. -/
theorem finite_projective_rankAtStalk_period (k : ℤ) (j : Fin (r + 1)) :
    let U := (D.lattice k j).toSubmodule
    let V := U.Subquotient ((PowerSeries.X : R⟦X⟧) • U)
    Module.Finite R V ∧ Module.Projective R V ∧
      ∀ x : PrimeSpectrum R, rankAtStalk V x = m * ∑ i, d i := by
  obtain ⟨u, v, h⟩ := D.flag
  have H := h.finite_projective_rankAtStalk_stage_subquotient k (m - 1) j j
  have hm := D.positive
  dsimp only at H ⊢
  rw [show k + 1 + (↑(m - 1 : ℕ) : ℤ) = k + m by omega,
    ← D.restrictScalars_lattice h.cyclic.bezout, ← D.restrictScalars_lattice h.cyclic.bezout,
    D.lattice_add_period] at H
  obtain ⟨_, hf, hp, hr⟩ := H
  let U := (D.lattice k j).toSubmodule
  let W := (PowerSeries.X : R⟦X⟧) • U
  let e : (U.restrictScalars R).Subquotient (W.restrictScalars R) ≃ₗ[R] U.Subquotient W :=
    Quotient.restrictScalarsEquiv R (W.comap U.subtype)
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun x ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, hr]
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ i.succ ≤ j) d
  simp only [not_le, ← Fin.le_castSucc_iff] at hs
  rw [add_right_comm, hs, add_comm, ← Nat.succ_mul, show (m - 1).succ = m by omega]

/-- Every projective lattice in the periodic flag has the required
rank at every prime of the power series ring. -/
theorem rankAtStalk_lattice (k : ℤ) (j : Fin (r + 1)) (x : PrimeSpectrum R⟦X⟧) :
    rankAtStalk (D.lattice k j).toSubmodule x = m * ∑ i, d i := by
  rw [PowerSeries.rankAtStalk_eq_rankAtStalk_subquotient_X]
  exact (D.finite_projective_rankAtStalk_period k j).2.2 _

include D in
/-- The rank of the ray factor on the punctured disc is forced by the
flag and the denominator of its slope. -/
theorem rankAtStalk (x : PrimeSpectrum R⸨X⸩) : Module.rankAtStalk M x = m * ∑ i, d i := by
  have he := L.toSubmodule.isBaseChange_subtype_of_span_eq_top
    (Submonoid.powers (PowerSeries.X : R⟦X⟧)) L.span_eq_top
  rw [Module.rankAtStalk_isBaseChange he]
  have hr := D.rankAtStalk_lattice 0 (Fin.last r)
    (PrimeSpectrum.comap (algebraMap R⟦X⟧ R⸨X⸩) x)
  rwa [lattice_zero, stage_last] at hr

end QPainleve.ToricQConnection.CyclicEndFlag
