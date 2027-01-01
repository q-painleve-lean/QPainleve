/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
public import QPainleve.RingTheory.PowerSeries.Rank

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

local instance : IsScalarTower R R⸨X⸩ M := .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

open Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (D : CyclicEndFlag p F m a t d L)

/-- The subquotient of two lattice positions has the prescribed jet rank,
including rank zero for reversed positions in the same degree. -/
theorem finite_projective_rankAtStalk_cyclicJet (k : ℤ) (n : ℕ) (i j : Fin (r + 1)) :
    let U := (D.lattice k i).toSubmodule.restrictScalars R
    let V := (D.lattice (k + n) j).toSubmodule.restrictScalars R
    Module.Finite R (U.Subquotient V) ∧ Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x = cyclicJetRank d n i j := by
  obtain ⟨u, v, h⟩ := D.flag
  dsimp only
  cases n with
  | zero =>
    rw [Nat.cast_zero, add_zero, cyclicJetRank_zero]
    exact (D.shift h.cyclic.bezout k).flag.finite_projective_rankAtStalk_subquotient j i
  | succ n =>
    rw [show k + (↑(n + 1 : ℕ) : ℤ) = k + 1 + n by omega,
      D.restrictScalars_lattice h.cyclic.bezout, D.restrictScalars_lattice h.cyclic.bezout]
    exact (h.finite_projective_rankAtStalk_stage_subquotient k n i j).2

/-- The jet between nested flag positions separated by `n` degrees is finite
projective. In a stationary degree, inclusion suffices even for reversed indices,
when the lattices coincide and the interval has rank zero. -/
theorem finite_projective_rankAtStalk_lattice_subquotient (k : ℤ) (n : ℕ) (i j : Fin (r + 1))
    (hj : n = 0 → D.lattice k j ≤ D.lattice k i) :
    let U := (D.lattice k i).toSubmodule.restrictScalars R
    let V := (D.lattice (k + n) j).toSubmodule.restrictScalars R
    D.lattice (k + n) j ≤ D.lattice k i ∧ Module.Finite R (U.Subquotient V) ∧
      Module.Projective R (U.Subquotient V) ∧
      ∀ x : PrimeSpectrum R, rankAtStalk (U.Subquotient V) x = cyclicJetRank d n i j := by
  refine ⟨?_, D.finite_projective_rankAtStalk_cyclicJet k n i j⟩
  by_cases hn : n = 0
  · simpa only [hn, Nat.cast_zero, add_zero] using hj hn
  calc
    D.lattice (k + n) j ≤ D.lattice (k + 1) j := D.lattice_left_antitone j (by omega)
    _ ≤ D.lattice (k + 1) (Fin.last r) := D.lattice_right_monotone _ (Fin.le_last j)
    _ = D.lattice k 0 := (D.lattice_first k).symm
    _ ≤ D.lattice k i := D.lattice_right_monotone _ (Fin.zero_le i)

/-- Each complete period, starting from any step, has coefficient rank
`m * ∑ i, d i`. The two partial flags at its ends are complementary. -/
theorem finite_projective_rankAtStalk_period (k : ℤ) (j : Fin (r + 1)) :
    let U := (D.lattice k j).toSubmodule
    let V := U.Subquotient ((PowerSeries.X : R⟦X⟧) • U)
    Module.Finite R V ∧ Module.Projective R V ∧
      ∀ x : PrimeSpectrum R, rankAtStalk V x = m * ∑ i, d i := by
  obtain ⟨u, v, h⟩ := D.flag
  have H := h.finite_projective_rankAtStalk_period D.m_pos k j
  dsimp only at H ⊢
  rw [← D.restrictScalars_lattice h.cyclic.bezout,
    smul_restrictScalars_of_forall (QPainleve.LaurentSeries.coordinate R M)
      (PowerSeries.X : R⟦X⟧) QPainleve.LaurentSeries.coordinate_apply_eq_X_smul] at H
  obtain ⟨hf, hp, hr⟩ := H
  let U := (D.lattice k j).toSubmodule
  let W := (PowerSeries.X : R⟦X⟧) • U
  let e : (U.restrictScalars R).Subquotient (W.restrictScalars R) ≃ₗ[R] U.Subquotient W :=
    Quotient.restrictScalarsEquiv R (W.comap U.subtype)
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun x ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e]
  exact hr x

/-- Every projective lattice in the periodic flag has the required
rank at every prime of the power series ring. -/
theorem rankAtStalk_lattice (k : ℤ) (j : Fin (r + 1)) (x : PrimeSpectrum R⟦X⟧) :
    rankAtStalk (D.lattice k j).toSubmodule x = m * ∑ i, d i := by
  rw [Submodule.rankAtStalk_eq_rankAtStalk_subquotient_X]
  exact (D.finite_projective_rankAtStalk_period k j).2.2 _

include D in
/-- The rank of the ray factor on the punctured disc is forced by the
flag and the denominator of its slope. -/
theorem rankAtStalk_eq (x : PrimeSpectrum R⸨X⸩) : Module.rankAtStalk M x = m * ∑ i, d i := by
  have he := L.toSubmodule.isBaseChange_subtype_of_span_eq_top
    (Submonoid.powers (PowerSeries.X : R⟦X⟧)) L.span_eq_top
  rw [Module.rankAtStalk_isBaseChange he]
  have hr := D.rankAtStalk_lattice 0 (Fin.last r)
    (PrimeSpectrum.comap (algebraMap R⟦X⟧ R⸨X⸩) x)
  rwa [lattice_zero, stage_last] at hr

end QPainleve.ToricQConnection.CyclicEndFlag
