/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Translate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Finite
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.LinearAlgebra.Quotient.Subquotient.Pointwise

/-!
# Finite intervals in a cyclic flag

The parameter translates the refinement by one step, while the chart
variable translates it through a full period. Thus every quotient between
two flag stages separated by any number of periods is finite projective.
-/

public section

open scoped Pointwise
open LinearEquiv Submodule

namespace QPainleve.ToricQConnection.HasCyclicFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p z F m a u v t d L C)

local notation "T" => z ^ u * F ^ v

include h

/-- Each flag stage contains one full period of the lattice. -/
theorem variable_smul_le (hm : 0 < m) (i : Fin (r + 1)) : z • L ≤ C i := by
  rw [← h.cyclic.period (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _)]
  refine le_trans ?_ (h.flag.mem_Icc i).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hk, pow_succ', mul_smul]
  exact smul_mono_right _ (pow_smul_le h.cyclic.step k)

/-- All intervals between a flag stage and a nonnegative parameter
translate of another stage are finite projective over the coefficients. -/
theorem finite_projective_subquotient_parameter (i j : Fin (r + 1)) (k : ℕ) :
    Module.Finite R ((C i).Subquotient ((T) ^ k • C j)) ∧
      Module.Projective R ((C i).Subquotient ((T) ^ k • C j)) := by
  cases k with
  | zero =>
    rw [pow_zero, one_smul]
    exact h.flag.finite_projective_subquotient i j
  | succ k =>
    have hstep := h.flag.finite_projective_subquotient (Fin.last r) 0
    rw [h.flag.first, h.flag.last] at hstep
    obtain ⟨_, _⟩ := hstep
    obtain ⟨hle, _, _⟩ := finite_projective_subquotient_pow_smul h.cyclic.step k
    have hj := h.flag.finite_projective_subquotient (Fin.last r) j
    rw [h.flag.last] at hj
    obtain ⟨_, _⟩ := hj
    obtain ⟨_, _⟩ := finite_projective_subquotient_smul ((T) ^ k) L (C j)
    have hlow := smul_mono_right ((T) ^ k) (h.flag.mem_Icc j).2
    have := finite_subquotient_trans (R := R) hle hlow
    have := projective_subquotient_trans (R := R) hle hlow
    obtain ⟨_, _⟩ := finite_projective_subquotient_smul (T) L ((T) ^ k • C j)
    have hi := h.flag.finite_projective_subquotient i 0
    rw [h.flag.first] at hi
    obtain ⟨_, _⟩ := hi
    have hu := (h.flag.mem_Icc i).1
    have hd := smul_mono_right (T) (hlow.trans hle)
    rw [pow_succ', mul_smul]
    exact ⟨finite_subquotient_trans hu hd, projective_subquotient_trans hu hd⟩

/-- In particular, one may take jets with respect to the chart variable,
independently of the chosen Bézout parameter. -/
theorem finite_projective_subquotient_variable (i j : Fin (r + 1)) (k : ℕ) :
    Module.Finite R ((C i).Subquotient (z ^ k • C j)) ∧
      Module.Projective R ((C i).Subquotient (z ^ k • C j)) := by
  have he : z ^ k • C j = (T) ^ (m * k) • C j := by
    simpa only [zpow_zero, mul_one, mul_zero, add_zero, ← Nat.cast_mul, zpow_natCast] using
      h.translate_eq k 0 j
  rw [he]
  exact h.finite_projective_subquotient_parameter i j _

/-- If the variable translates exhaust the punctured space, the lattice
stays embedded after arbitrary base change. -/
theorem isPure_subtype (hex : ⨆ j : ℤ, z ^ j • L = ⊤) : L.subtype.IsPure := by
  have htop : ⨆ j : ℤ, (T) ^ j • L = ⊤ := by
    refine top_unique (hex.ge.trans (iSup_le fun j ↦ ?_))
    have he := h.translate_eq j 0 (Fin.last r)
    rw [h.flag.last, zpow_zero, mul_one, mul_zero, add_zero] at he
    rw [he]
    exact le_iSup (fun k : ℤ ↦ (T) ^ k • L) _
  have hs := h.flag.finite_projective_subquotient (Fin.last r) 0
  rw [h.flag.first, h.flag.last] at hs
  obtain ⟨_, _⟩ := hs
  have hi := isPure_subtype_of_flat_grades h.cyclic.antitone htop (c := 0) fun j _ ↦ by
    rw [zpow_add, zpow_one, mul_smul]
    obtain ⟨_, _⟩ := finite_projective_subquotient_smul ((T) ^ j) L ((T) • L)
    infer_instance
  rwa [zpow_zero, one_smul] at hi

end QPainleve.ToricQConnection.HasCyclicFlag
