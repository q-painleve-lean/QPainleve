/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.LinearAlgebra.Pi.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Increasing
import QPainleve.Order.Int

/-!
# Killing a finitely generated diagonal cokernel

The diagonal for a finite collection of exhaustive filtrations is
surjective sufficiently far down if its cokernel at any one tuple of
bounds is finitely generated.
-/

public section

namespace Submodule

open LinearMap

variable {ι R M : Type*} [Finite ι]

section

variable [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ j, F i j = ⊤)

include ha hex in
/-- Tuples of sections admit a common lower bound in the respective
filtrations, including when the indexing type is empty. -/
theorem iSup_pi_neg_nat_eq_top :
    (⨆ n : ℕ, Submodule.pi Set.univ fun i ↦ F i (-(n : ℤ))) = ⊤ := by
  have hm (i : ι) : Monotone fun n : ℕ ↦ F i (-(n : ℤ)) :=
    fun _ _ h ↦ ha i (by omega)
  have he (i : ι) : (⨆ n : ℕ, F i (-(n : ℤ))) = ⊤ := by
    have hi : (⨆ n : ℕ, F i (-(n : ℤ))) = ⨆ j : ℤᵒᵈ, F i (OrderDual.ofDual j) :=
      (show Monotone (fun j : ℤᵒᵈ ↦ F i (OrderDual.ofDual j)) from
        fun _ _ h ↦ ha i h).iSup_comp_eq
        (s := fun n : ℕ ↦ OrderDual.toDual (-(n : ℤ))) fun j ↦
          ⟨(-OrderDual.ofDual j).toNat, show -↑(-OrderDual.ofDual j).toNat ≤ OrderDual.ofDual j by
            omega⟩
    rw [hi]
    exact hex i
  rw [iSup_pi_of_monotone _ hm]
  simp only [he]
  exact pi_top Set.univ

end

variable [Ring R] [AddCommGroup M] [Module R M] {F : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ j, F i j = ⊤)

include ha hex in
/-- Finite generation of the cokernel at one tuple of bounds suffices
for surjectivity at a common bound below the given tuple. -/
theorem exists_surjective_pi_mkQ (c : ι → ℤ)
    [hq : Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸
      LinearMap.range (filtrationDiagonal F c))] :
    ∃ n : ℕ, (fun _ ↦ -(n : ℤ)) ≤ c ∧
      Function.Surjective (filtrationDiagonal F (fun _ ↦ -(n : ℤ))) := by
  have hf := hq
  rw [filtrationDiagonal_def] at hf
  simp only [filtrationDiagonal_def]
  obtain ⟨b, hb⟩ := Int.exists_uniform_lower c
  let P (k : ℕ) (i : ι) := F i (-(k : ℤ))
  have hm : Monotone P := fun _ _ h i ↦ ha i (by omega)
  have hl : (fun i ↦ F i (c i)) ≤ P b := fun i ↦ ha i (hb i)
  have hs : Function.Surjective (LinearMap.pi fun i ↦ (⨆ k, P k i).mkQ) := by
    rw [surjective_pi_mkQ_iff_range_const_sup, ← iSup_pi_of_monotone
      (fun i k ↦ P k i) (fun i _ _ h ↦ hm h i), iSup_pi_neg_nat_eq_top ha hex, sup_top_eq]
  obtain ⟨k, hb', hk⟩ := (exists_surjective_pi_mkQ_iff_iSup (hfin := hf) hm hl).mpr hs
  exact ⟨k, fun i ↦ le_trans (by dsimp; omega) (hb i), hk⟩

end Submodule
