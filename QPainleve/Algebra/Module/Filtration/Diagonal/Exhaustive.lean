/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.LinearAlgebra.Pi.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Basic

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
  have h := exists_surjective_filtrationDiagonal_weighted_iff (c := c)
    (l := fun _ ↦ 0) (b := fun _ ↦ 1) ha (by simp) (fun i _ ↦ hex i)
  have hs : Function.Surjective (LinearMap.pi fun _ : ι ↦ (⊤ : Submodule R M).mkQ) :=
    Function.surjective_to_subsingleton _
  obtain ⟨k, hk, hs⟩ := h.mpr hs
  rw [Nat.cast_one, mul_one, zero_sub] at hk hs
  exact ⟨k, hk, hs⟩

end Submodule
