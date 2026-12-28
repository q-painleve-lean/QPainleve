/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.Algebra.Module.Filtration.Localization
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import QPainleve.Algebra.Module.Submodule.Directed

/-! # Exhaustion along weighted bounds -/

public section

namespace Submodule

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}

/-- Negative or stationary bounds define an increasing sequence. -/
theorem monotone_intersectionStep_add_nsmul (ha : ∀ i, Antitone (F i))
    (hb : ∀ i, b i ≤ 0) (l : ι → ℤ) :
    Monotone fun k : ℕ ↦ intersectionStep F (l + k • b) := by
  refine monotone_nat_of_le_succ fun k ↦ antitone_intersectionStep F ha ?_
  rw [succ_nsmul, ← add_assoc]
  intro i
  exact add_le_of_nonpos_right (hb i)

/-- Along strictly negative weights the simultaneous bounds exhaust the
intersection of the individual unions. The rows need not be exhaustive. -/
theorem iSup_intersectionStep_add_nsmul [Finite ι] (ha : ∀ i, Antitone (F i))
    (hb : ∀ i, b i < 0) (l : ι → ℤ) :
    (⨆ k : ℕ, intersectionStep F (l + k • b)) = ⨅ i, ⨆ n, F i n := by
  simp only [intersectionStep_def, Pi.add_apply, Pi.smul_apply]
  have hm : Monotone fun k : ℕ ↦ fun i ↦ F i (l i + k • b i) := by
    refine monotone_nat_of_le_succ fun k i ↦ ha i ?_
    rw [succ_nsmul, ← add_assoc]
    exact add_le_of_nonpos_right (hb i).le
  rw [iSup_iInf_eq_iInf_iSup_of_monotone hm]
  refine iInf_congr fun i ↦ le_antisymm (iSup_comp_le (F i) _) (iSup_mono' fun n ↦ ?_)
  refine ⟨(l i - n).toNat, ha i ?_⟩
  have he : b i ≤ -1 := by have := hb i; omega
  have h := nsmul_le_nsmul_right he (l i - n).toNat
  rw [smul_neg, nsmul_one] at h
  omega

/-- A shift of weight `b` reflects membership between consecutive weighted
bounds. No invertibility or sign condition is required here. -/
theorem mem_intersectionStep_add_succ_nsmul_iff {T : M → M}
    (hs : ∀ i n x, T x ∈ F i (n + b i) ↔ x ∈ F i n)
    (l : ι → ℤ) (k : ℕ) (x : M) :
    T x ∈ intersectionStep F (l + (k + 1) • b) ↔
      x ∈ intersectionStep F (l + k • b) := by
  rw [succ_nsmul, ← add_assoc]
  simp only [mem_intersectionStep, Pi.add_apply, hs]

end Submodule

/-- For an invertible shift, simultaneous lower bounds on finitely many
exhaustive positive filtrations disappear upon inverting the parameter. -/
theorem IsLocalizedModule.iInf_of_positive_shift {A M ι : Type*}
    [CommSemiring A] [AddCommMonoid M] [Module A M] [Finite ι] {z : A}
    {P : ι → ℤ → Submodule A M}
    (hz : Function.Bijective fun x : M ↦ z • x)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : ∀ i n, ∀ x ∈ P i n, z • x ∈ P i (n + 1)) (l : ι → ℤ) :
    IsLocalizedModule (Submonoid.powers z) (⨅ i, P i (l i)).subtype := by
  have := hz.isLocalizedModule_id_powers
  exact of_iInf_of_exhaustive (Submonoid.powers z) LinearMap.id ha hex
    (fun i n x hx ↦ ⟨⟨z, Submonoid.mem_powers _⟩, hs i n x hx⟩) l
