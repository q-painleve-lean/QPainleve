/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Tails
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Image

/-!
# Index bounds from support constraints on a quotient

Two inclusions in opposite tails suffice for the bound. Equality detects
all the images, including those at the unconstrained labels.
-/

public section

open LinearMap Module Finsupp Set Function

namespace Submodule

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {P : ι → Submodule K M}

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))

variable [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (P i)))]
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))]

/-- Enlarging the quotient steps increases the index sum by a nonnegative
amount, vanishing exactly when every step is the actual image. -/
theorem index_le_diagonalIndex_ker_add_of_surjective {Q : ι → Submodule K N}
    {f : M →ₗ[K] N} (hf : Surjective f) (h : ∀ i, (P i).map f ≤ Q i)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (Q i)))] :
    let d := diagonalIndex P (ker f) + (LinearMap.pi fun i ↦ mkQ (Q i)).index
    (D).index ≤ d ∧ ((D).index = d ↔ ∀ i, (P i).map f = Q i) := by
  dsimp only
  constructor
  · rw [diagonalIndex_ker_add_of_surjective P Q f h hf]
    exact le_add_of_nonneg_right (by positivity)
  have := finiteDimensional_ker_pi_mkQ_comap Q (LinearMap.range f).injective_subtype
  simpa only [range_eq_top.mpr hf, diagonalIndex_top, LinearMap.isStrict_iff, top_inf_eq] using
    (eq_comm.trans (diagonalIndex_ker_add_range_eq_iff P Q f h))

/-- Two bounds on the supports of images give a sharp index inequality
for an arbitrary surjection onto a sequence space with finite-dimensional
coefficients. Equality forces both bounds to be attained and every
other step to map onto the whole target. -/
theorem index_le_diagonalIndex_ker_add_of_map_le_tails [FiniteDimensional K N]
    {f : M →ₗ[K] (ℤ →₀ N)} (hf : Surjective f) {i j : ι} (hij : i ≠ j) {p q : ℤ}
    (hi : (P i).map f ≤ supported N K (Ici p)) (hj : (P j).map f ≤ supported N K (Iic q)) :
    let d := diagonalIndex P (ker f) + (q - p + 1) * finrank K N
    (D).index ≤ d ∧ ((D).index = d ↔
      (P i).map f = supported N K (Ici p) ∧ (P j).map f = supported N K (Iic q) ∧
      ∀ k, k ≠ i → k ≠ j → (P k).map f = ⊤) := by
  classical
  let Q : ι → Submodule K (ℤ →₀ N) := fun k ↦
    if k = i then supported N K (Ici p) else if k = j then supported N K (Iic q) else ⊤
  have h₁ : Q i = supported N K (Ici p) := by simp [Q]
  have h₂ : Q j = supported N K (Iic q) := by simp [Q, hij.symm]
  have ht (k : ι) (ki : k ≠ i) (kj : k ≠ j) : Q k = ⊤ := by simp [Q, ki, kj]
  let e := LinearEquiv.refl K (ℤ →₀ N)
  have he₁ : (Q i).map e.toLinearMap = supported N K (Ici p) := by simp [e, h₁]
  have he₂ : (Q j).map e.toLinearMap = supported N K (Iic q) := by simp [e, h₂]
  have := (finite_pi_mkQ_of_tails ht e he₁ he₂ hij).1
  have hle (k : ι) : (P k).map f ≤ Q k := by
    by_cases ki : k = i
    · rwa [ki, h₁]
    by_cases kj : k = j
    · rwa [kj, h₂]
    rw [ht k ki kj]
    exact le_top
  dsimp only
  rw [← index_pi_mkQ_of_tails hij ht e he₁ he₂]
  obtain ⟨hl, he⟩ := index_le_diagonalIndex_ker_add_of_surjective hf hle
  refine ⟨hl, he.trans ⟨fun h ↦ ⟨(h i).trans h₁, (h j).trans h₂,
    fun k ki kj ↦ (h k).trans (ht k ki kj)⟩, ?_⟩⟩
  rintro ⟨hi', hj', hk⟩ k
  by_cases ki : k = i
  · rw [ki, h₁, hi']
  by_cases kj : k = j
  · rw [kj, h₂, hj']
  rw [ht k ki kj, hk k ki kj]

end Submodule
