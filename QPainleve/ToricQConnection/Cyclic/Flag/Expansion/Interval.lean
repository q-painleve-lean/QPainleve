/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
public import QPainleve.ToricQConnection.Cyclic.Flag.PeriodRank
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

/-!
# Intervals of the rows cut out by cyclic flags

Approximation modulo the smaller lattice identifies the subquotient
of two cuts on sections with the corresponding jet in the formal
factor. The projection to this factor need not itself be injective.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries Submodule Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R M W : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {p : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    (D : CyclicEndFlag p F m a t d L)
    [AddCommGroup W] [Module R W] {f : W →ₗ[R] M}

/-- A spanning expansion realizes the full jet, including the two
partial flag intervals. In a stationary degree, reversed positions
also give the specified rank, namely zero. -/
theorem finite_projective_rankAtStalk_expansionStep_subquotient
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (k : ℤ) (n : ℕ) (i j : Fin (r + 1)) :
    let V := (D.expansionStep f k i).Subquotient (D.expansionStep f (k + n) j)
    Module.Finite R V ∧ Projective R V ∧
      ∀ x : PrimeSpectrum R, rankAtStalk V x = cyclicJetRank d n i j := by
  obtain ⟨hfin, hp, hr⟩ := D.finite_projective_rankAtStalk_cyclicJet k n i j
  let U := (D.lattice k i).toSubmodule.restrictScalars R
  let V := (D.lattice (k + n) j).toSubmodule.restrictScalars R
  have he : Nonempty ((U.comap f).Subquotient (V.comap f) ≃ₗ[R] U.Subquotient V) := by
    by_cases hj : n = 0 → D.lattice k j ≤ D.lattice k i
    · have h : V ≤ U := fun _ hx ↦
        (D.finite_projective_rankAtStalk_lattice_subquotient k n i j hj).1 hx
      exact ⟨Subquotient.comapEquivOfLeSup f h (le_top.trans_eq ((sup_comm _ _).trans
        (LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top hz hf
          (D.lattice (k + n) j).span_eq_top)).symm)⟩
    push Not at hj
    have hij := le_of_not_ge (fun h ↦ hj.2 (D.lattice_right_monotone k h))
    have h : U ≤ V := by
      simp only [V, hj.1, Nat.cast_zero, add_zero]
      exact fun _ hx ↦ D.lattice_right_monotone k hij hx
    have := Subquotient.subsingleton_iff.mpr h
    have := Subquotient.subsingleton_iff.mpr (comap_mono (f := f) h)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨e⟩ := he
  dsimp only
  rw [expansionStep_eq_comap, expansionStep_eq_comap]
  exact ⟨Module.Finite.equiv e.symm, Projective.of_equiv e.symm,
    fun x ↦ (congrFun (rankAtStalk_eq_of_equiv e) x).trans (hr x)⟩

end QPainleve.ToricQConnection.CyclicEndFlag
