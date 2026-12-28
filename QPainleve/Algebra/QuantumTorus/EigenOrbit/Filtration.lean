/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.ToOrbit
import QPainleve.Algebra.Module.Filtration.Orbit.Basic
import Mathlib.Data.Int.Interval

/-! # Opposite filtration bounds on the orbit of a functional -/

public section

open Module LinearMap Finsupp Set

namespace QPainleve.IntegralTorus.eigenOrbit

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q : Rˣ} {p : Operators q (Module.End R M)} {l : Dual R M}
    {P Q : ℤ → Submodule R M} {s t : ℤ}

/-- A cut at s kills the j-th translated coefficient on the n-th step
whenever the translate sends that step inside the cut. -/
theorem translate_eq_zero_of_mem {d : ℤ} (ha : Antitone P)
    (hp : ∀ i x, p.F • x ∈ P (i + d) ↔ x ∈ P i) (hl : P s ≤ ker l)
    {n : ℤ} {x : M} (hx : x ∈ P n) {j : ℤ} (hj : s ≤ n - j * d) :
    l (p.F ^ (-j) • x) = 0 := by
  have he := (LinearEquiv.zpow_mem_step_iff
    (T := GeneralLinearGroup.generalLinearEquiv R M p.F) (F := P) (b := d) hp n (-j) x).mpr hx
  rw [← map_zpow, neg_mul, ← sub_eq_add_neg] at he
  exact hl (ha hj he)

variable (ha : Antitone P) (hb : Antitone Q)
    (hp : ∀ i x, p.F • x ∈ P (i + 1) ↔ x ∈ P i)
    (hq : ∀ i x, p.F • x ∈ Q (i + -1) ↔ x ∈ Q i)

include ha hb hp hq in
/-- Each vector has finite support in the quotient orbit as soon as the
functional kills one step of each of two exhaustive opposite filtrations. -/
theorem hasFiniteTranslates_of_cuts (ep : ⨆ n, P n = ⊤) (eq : ⨆ n, Q n = ⊤)
    (hl : P s ⊔ Q t ≤ ker l) : HasFiniteTranslates p l := by
  rw [hasFiniteTranslates_iff]
  intro x
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ ha.directed_le (x := x)).mp
    (by rw [ep]; exact Submodule.mem_top)
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hb.directed_le (x := x)).mp
    (by rw [eq]; exact Submodule.mem_top)
  refine (finite_Ioo (i - s) (t - k)).subset fun j hj ↦ ⟨?_, ?_⟩
  · exact lt_of_not_ge fun h ↦ hj (translate_eq_zero_of_mem ha hp
      (sup_le_iff.mp hl).1 hi (j := j) (by omega))
  · exact lt_of_not_ge fun h ↦ hj (translate_eq_zero_of_mem hb hq
      (sup_le_iff.mp hl).2 hk (j := j) (by omega))

include ha in
/-- Vanishing on a cut is equivalent to a support bound in every degree.
This works for any shift, including a stationary filtration. -/
theorem le_ker_iff_map_le_supported {d : ℤ}
    (ht : ∀ i x, p.F • x ∈ P (i + d) ↔ x ∈ P i) (h : HasFiniteTranslates p l) :
    P s ≤ ker l ↔ ∀ n, (P n).map (toOrbit h) ≤ supported R R {j | n - j * d < s} := by
  constructor
  · rintro hl n _ ⟨x, hx, rfl⟩
    rw [mem_supported']
    intro j hj
    rw [toOrbit_apply]
    exact translate_eq_zero_of_mem ha ht hl hx (j := j) (le_of_not_gt hj)
  · intro hm x hx
    have hz := (mem_supported' R _).mp (hm s (Submodule.mem_map_of_mem hx)) 0 (by simp)
    simpa using hz

end QPainleve.IntegralTorus.eigenOrbit
