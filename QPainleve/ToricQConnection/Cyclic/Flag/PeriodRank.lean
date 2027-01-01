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
