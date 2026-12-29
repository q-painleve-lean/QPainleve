/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Lifting
public import QPainleve.LinearAlgebra.Submodule.Filtration

/-! # The generalized eigenspace on a scalar step -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ a : R} (P : Submodule R M) {Q : Submodule R M}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

variable (h : Q ≤ P) (ha : ∀ x ∈ P, T x - a • x ∈ Q)

include h ha

/-- If the scalar differs from the chosen eigenvalue by a nilpotent,
the whole step lifts from the primary component provided the shifted
operator is surjective modulo that component on the lower step. -/
theorem le_sup_maxGenEigenspace_of_scalar (hQ : Q ≤ Q.map D ⊔ E)
    (hn : IsNilpotent (a - μ)) : P ≤ Q ⊔ E := by
  obtain ⟨k, hk⟩ := hn
  intro x hx
  apply Q.mem_sup_maxGenEigenspace_of_pow_mem hQ (k := k)
  have hs := T.sub_smul_mem_of_scalar ha μ
  simpa only [hk, zero_smul, sub_zero] using
    (D).pow_sub_smul_mem_of_scalar ((D).le_comap_of_scalar h (a - μ) hs) hs k hx

/-- A unit difference forces the two intersections to agree. -/
theorem inf_genEigenspace_eq_of_scalar (n : ℕ∞) (hu : IsUnit (a - μ)) :
    P ⊓ T.genEigenspace μ n = Q ⊓ T.genEigenspace μ n := by
  refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf_right _ h)
  rintro x ⟨hx, hx'⟩
  obtain ⟨k, -, hk⟩ := mem_genEigenspace.mp hx'
  rw [LinearMap.mem_ker] at hk
  have hs := T.sub_smul_mem_of_scalar ha μ
  have ht := (D).pow_sub_smul_mem_of_scalar ((D).le_comap_of_scalar h (a - μ) hs) hs k hx
  rwa [hk, zero_sub, neg_mem_iff, smul_mem_iff_of_isUnit _ (hu.pow k)] at ht

/-- Surjectivity modulo the generalized eigenspace propagates up a
scalar step of either kind. -/
theorem le_map_sup_maxGenEigenspace_of_scalar (hQ : Q ≤ Q.map D ⊔ E)
    (hd : IsNilpotent (a - μ) ∨ IsUnit (a - μ)) : P ≤ P.map D ⊔ E := by
  have hl : Q ≤ P.map D ⊔ E := hQ.trans (sup_le_sup (map_mono h) le_rfl)
  rcases hd with hn | hu
  · exact (P.le_sup_maxGenEigenspace_of_scalar h ha hQ hn).trans (sup_le hl le_sup_right)
  · intro x hx
    obtain ⟨u, he⟩ := hu
    obtain ⟨y, hy, hxy⟩ := (D).exists_sub_mem_of_unit_scalar (Q := Q) u
      (by rw [he]; exact T.sub_smul_mem_of_scalar ha μ) x hx
    exact (sub_mem_iff_right _ (mem_sup_left (mem_map_of_mem hy))).mp (hl hxy)

end Submodule
