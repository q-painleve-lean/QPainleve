/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sum
import Mathlib.LinearAlgebra.Matrix.DotProduct
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-!
# Recurrence for the pole windows on a chart

The signed weight b moves individual lower bounds. To allow poles only
at the opposite end we use n times the negative part of b, with its sign.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection.Filtration

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {b : ι → ℤ} {T : M ≃ₗ[R] M}

/-- The bound allowing n poles at the opposite end, with multiplicities. -/
def poleBound (b : ι → ℤ) (n : ℕ) : ι → ℤ := n • (b ⊓ 0)

theorem poleBound_succ (b : ι → ℤ) (n : ℕ) :
    poleBound b (n + 1) = poleBound b n + (b ⊓ 0) := succ_nsmul _ _

@[simp] theorem poleBound_apply (b : ι → ℤ) (n : ℕ) (i : ι) :
    poleBound b n i = n * min (b i) 0 := by
  simp [poleBound]

@[simp] theorem poleBound_zero (b : ι → ℤ) : poleBound b 0 = 0 := zero_smul _ _

/-- Increasing the pole allowance weakens each lower bound. -/
theorem antitone_poleBound (b : ι → ℤ) : Antitone (poleBound b) :=
  fun _ _ h ↦ nsmul_le_nsmul_left_of_nonpos (show b ⊓ 0 ≤ 0 from inf_le_right) h

/-- The pole windows form an increasing sequence. -/
theorem monotone_intersectionStep_poleBound (ha : ∀ i, Antitone (F i)) (b : ι → ℤ) :
    Monotone fun n ↦ intersectionStep F (poleBound b n) :=
  (antitone_intersectionStep F ha).comp (antitone_poleBound b)

/-- A nonnegative label stays at its original bound in every pole window. -/
theorem iSup_poleBound_le {i : ι} (hi : 0 ≤ b i) :
    (⨆ n, intersectionStep F (poleBound b n)) ≤ F i 0 := by
  refine iSup_le fun n ↦ ?_
  simpa [min_eq_right hi] using intersectionStep_le F (h := poleBound b n) i

/-- The increasing pole windows exhaust precisely the chart cut out by
the vertical and positive labels. Only the negative labels need exhaustion. -/
theorem mem_iSup_poleBound_iff [Finite ι] (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, b i < 0 → ⨆ n, F i n = ⊤) (x : M) :
    x ∈ ⨆ n, intersectionStep F (poleBound b n) ↔ ∀ i, 0 ≤ b i → x ∈ F i 0 := by
  constructor
  · intro hx i hi
    exact iSup_poleBound_le hi hx
  · intro hx
    have he (i : ι) : ∃ n : ℕ, x ∈ F i (poleBound b n i) := by
      rcases lt_or_ge (b i) 0 with hi | hi
      · obtain ⟨k, hk⟩ := (mem_iSup_of_directed _ (ha i).directed_le).mp
          (show x ∈ ⨆ n, F i n by rw [hex i hi]; exact mem_top)
        obtain ⟨n, hn⟩ := exists_nsmul_lt hi k
        exact ⟨n, ha i (by simpa [min_eq_left hi.le, nsmul_eq_mul] using hn.le) hk⟩
      · exact ⟨0, by simpa using hx i hi⟩
    simp only [intersectionStep_def]
    rw [show (⨆ n, ⨅ i, F i (poleBound b n i)) = ⨅ i, ⨆ n, F i (poleBound b n i) from
      iSup_iInf_eq_iInf_iSup_of_monotone (P := fun n i ↦ F i (poleBound b n i))
        fun _ _ h i ↦ ha i (antitone_poleBound b h i)]
    exact (mem_iInf _).mpr fun i ↦ (mem_iSup_of_directed _
      (show Monotone fun n ↦ F i (poleBound b n i) from
        fun _ _ h ↦ ha i (antitone_poleBound b h i)).directed_le).mpr (he i)

/-- Pulling a pole window back by one shift inside the chart lowers the
allowed pole order by one. -/
theorem mem_poleBound_succ_shift_iff (ha : ∀ i, Antitone (F i))
    (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i))
    {x : M} (hx : ∀ i, 0 < b i → x ∈ F i 0) (n : ℕ) :
    T x ∈ intersectionStep F (poleBound b (n + 1)) ↔ x ∈ intersectionStep F (poleBound b n) := by
  have he : x ∈ intersectionStep F (poleBound b n) ↔
      T x ∈ intersectionStep F (poleBound b n + b) := by
    rw [← map_intersectionStep ht, map_equiv_eq_comap_symm, mem_comap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [he, mem_intersectionStep, mem_intersectionStep]
  apply forall_congr'
  intro i
  simp only [poleBound_apply, Pi.add_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rcases le_or_gt (b i) 0 with hi | hi
  · rw [min_eq_left hi]
  · have hm : T x ∈ F i (b i) := by
      simpa only [zero_add, ht, LinearEquiv.coe_toLinearMap] using
        mem_map_of_mem (f := T.toLinearMap) (hx i hi)
    simp [min_eq_right hi.le, hm, ha i hi.le hm]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {T : M ≃ₗ[R] M} [Fintype ι] {d : ι → ℤ}

/-- The rank increment per pole is the total weighted multiplicity at the
opposite end. -/
theorem poleBound_dotProduct (b d : ι → ℤ) (n : ℕ) :
    poleBound b n ⬝ᵥ d = (n : ℤ) * ((b ⊓ 0) ⬝ᵥ d) := by
  rw [poleBound, smul_dotProduct, nsmul_eq_mul]

/-- Every pole bound satisfies the strict inequality for the expected fiber formula. -/
theorem poleBound_dotProduct_lt_one (b : ι → ℤ) (hd : 0 ≤ d) (n : ℕ) :
    poleBound b n ⬝ᵥ d < 1 := by
  rw [poleBound_dotProduct]
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by
      simpa only [zero_dotProduct] using dotProduct_le_dotProduct_of_nonneg_right
        (show b ⊓ 0 ≤ 0 from inf_le_right) hd)) zero_lt_one

/-- All pole windows have positive expected rank, growing linearly in n. -/
theorem HasExpectedFibers.pole_rank (hr : HasExpectedFibers F d) (hd : 0 ≤ d)
    (b : ι → ℤ) (n : ℕ) (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField
      (TensorProduct R p.asIdeal.ResidueField (intersectionStep F (poleBound b n))) =
      1 + n * (-((b ⊓ 0) ⬝ᵥ d)).toNat := by
  have hn : (b ⊓ 0) ⬝ᵥ d ≤ 0 := by
    simpa only [zero_dotProduct] using dotProduct_le_dotProduct_of_nonneg_right
      (show b ⊓ 0 ≤ 0 from inf_le_right) hd
  rw [hr.rank _ (poleBound_dotProduct_lt_one b hd n) p, poleBound_dotProduct]
  · rw [sub_eq_add_neg, ← mul_neg, Int.toNat_add (by decide)
      (mul_nonneg (by positivity) (neg_nonneg.mpr hn)), Int.toNat_mul (by positivity)
        (neg_nonneg.mpr hn)]
    simp

/-- Each new pole window is generated by the preceding window together
with its translate. Balance makes the common refinement positive. -/
theorem HasExpectedFibers.pole_recurrence (hr : HasExpectedFibers F d)
    (ha : ∀ i, Antitone (F i)) (hd : 0 ≤ d) (hb : b ⬝ᵥ d = 0)
    (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i)) (n : ℕ) :
    intersectionStep F (poleBound b (n + 2)) =
      intersectionStep F (poleBound b (n + 1)) ⊔
      (intersectionStep F (poleBound b (n + 1))).map T.toLinearMap := by
  let h := poleBound b (n + 1)
  have he : h ⊓ (h + b) = poleBound b (n + 2) := by
    rw [show poleBound b (n + 2) = h + (b ⊓ 0) from poleBound_succ b _,
      add_inf, add_zero, inf_comm]
  have hu : h ⊔ (h + b) = poleBound b n + b := by
    rw [show h ⊔ (h + b) = h + (0 ⊔ b) by rw [add_sup, add_zero]]
    unfold h
    rw [poleBound_succ, add_assoc, sup_comm, inf_add_sup, add_zero]
  have hs : (h ⊔ (h + b)) ⬝ᵥ d < 1 := by
    rw [hu, add_dotProduct, hb, add_zero]
    exact poleBound_dotProduct_lt_one b hd n
  rw [map_intersectionStep ht, hr.sup_intersectionStep ha hd hs, he]

end QPainleve.ToricQConnection.Filtration
