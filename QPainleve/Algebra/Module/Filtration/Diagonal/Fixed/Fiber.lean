/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype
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
to be exhaustive. The cokernel before relaxing them must be finite,
but the individual principal parts can be infinite. -/
theorem exists_surjective_filtrationDiagonal_weighted_of_fibers [Finite ι]
    (ha : ∀ i, Antitone (F i)) (hx : ∀ i, b i ≠ 0 → ⨆ j, F i j = ⊤)
    (hc : Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)))
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i : I ↦ ((F i (c i)).baseChange K).mkQ)) :
    ∃ k : ℕ, Surjective (filtrationDiagonal F (fun i ↦ c i - (k : ℤ) * b i)) := by
  have ht := hc
  rw [filtrationDiagonal_def] at ht
  have hf := finite_quotient_range_pi_subtype (fun i ↦ (F i (c i)).mkQ) (fun i ↦ b i = 0) ht
  have h := surjective_pi_mkQ_of_forall_exists_baseChange (fun i : I ↦ F i (c i)) hf hs
  obtain ⟨k, -, hk⟩ := (exists_surjective_filtrationDiagonal_weighted_iff (c := c) (l := c)
    ha (fun _ _ ↦ le_rfl) hx).mpr
      ((surjective_pi_mkQ_ite_top_iff (fun i ↦ F i (c i)) (fun i ↦ b i = 0)).mpr h)
  exact ⟨k, hk⟩

end Submodule
