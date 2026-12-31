/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Basic
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Fiber

/-! # A common bound for lifting with fixed rows tested on closed fibers -/

public section

open LinearMap Function

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {b : ι → ℕ}

local notation "I" => {i // b i = 0}

/-- A single check on the fixed quotients above each closed point
suffices for a uniform bound on the other rows. Only the latter have
to be decreasing and exhaustive below the reference cut.
The cokernel before relaxing them must be finite,
but the individual principal parts can be infinite. -/
theorem exists_surjective_filtrationDiagonal_weighted_of_fibers [Finite ι]
    (ha : ∀ i, b i ≠ 0 → AntitoneOn (F i) (Set.Iic (c i)))
    (hx : ∀ i, b i ≠ 0 → (⨆ j ≤ c i, F i j) = ⊤)
    (hc : Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)))
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : I ↦ ((F i (c i)).baseChange K).mkQ)) :
    ∃ k : ℕ, Surjective (filtrationDiagonal F (fun i ↦ c i - (k : ℤ) * b i)) := by
  have ht := hc
  rw [filtrationDiagonal_def] at ht
  have hf := finite_quotient_range_pi_subtype (fun i ↦ (F i (c i)).mkQ) (fun i ↦ b i = 0) ht
  have h := surjective_pi_mkQ_of_forall_exists_baseChange (fun i : I ↦ F i (c i)) hf hs
  let G (i : ι) (j : ℤ) := F i (if b i = 0 then c i else min j (c i))
  have hg (i) : Antitone (G i) := by
    by_cases hi : b i = 0
    · simpa only [G, ite_eq_left hi] using (antitone_const : Antitone fun _ : ℤ ↦ F i (c i))
    · intro x y hxy
      simp only [G, ite_eq_right hi]
      exact ha i hi (min_le_right x (c i)) (min_le_right y (c i)) (min_le_min hxy le_rfl)
  have he (i) (hi : b i ≠ 0) : ⨆ j, G i j = ⊤ := by
    refine top_unique ((hx i hi).ge.trans (iSup₂_le fun j hj ↦ ?_))
    exact le_iSup_of_le j (by simp [G, hi, min_eq_left hj])
  have hgc : (fun i ↦ G i (c i)) = fun i ↦ F i (c i) := by ext i; simp [G]
  let onto (P : ι → Submodule R M) := Surjective (LinearMap.pi fun i ↦ (P i).mkQ)
  have : Module.Finite R ((∀ i, M ⧸ G i (c i)) ⧸ LinearMap.range (filtrationDiagonal G c)) := by
    rw [filtrationDiagonal_def]
    let finite (P : ι → Submodule R M) :=
      Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))
    exact (congrArg finite hgc).mpr ht
  obtain ⟨k, -, hk⟩ := (exists_surjective_filtrationDiagonal_weighted_iff (c := c) (l := c)
    hg (fun _ _ ↦ le_rfl) he).mpr (by
      let fixed (P : ι → Submodule R M) := onto fun i ↦ if b i = 0 then P i else ⊤
      apply (congrArg fixed hgc).mpr
      exact (surjective_pi_mkQ_ite_top_iff (fun i ↦ F i (c i)) (fun i ↦ b i = 0)).mpr h)
  refine ⟨k, ?_⟩
  have heq (i) : G i (c i - (k : ℤ) * b i) = F i (c i - (k : ℤ) * b i) := by
    by_cases hi : b i = 0
    · simp [G, hi]
    · simp [G, hi, min_eq_left (sub_le_self (c i) (show 0 ≤ (k : ℤ) * b i by positivity))]
  rw [filtrationDiagonal_def] at hk ⊢
  exact (congrArg onto (funext heq)).mp hk

end Submodule
