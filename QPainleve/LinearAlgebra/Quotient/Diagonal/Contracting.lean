/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Increasing

/-! # Finite cokernel for a contracting family of quotient conditions

If a surjective operator eventually sends each vector into each row
and preserves the rows, a finite cokernel must vanish.
-/

public section

open LinearMap Function

namespace Submodule

variable {ι R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    (P : ι → Submodule R W)

local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

/-- Each row may be prescribed by an independent representative.
Surjectivity means that one representative works for all rows. -/
theorem surjective_pi_mkQ_iff_exists_sub_mem :
    Surjective Δ ↔ ∀ x : ι → W, ∃ y : W, ∀ i, x i - y ∈ P i := by
  have h := Surjective.piMap (f := fun i ↦ ⇑(P i).mkQ) fun i ↦ (P i).mkQ_surjective
  rw [Surjective, h.forall]
  simp only [eq_comm (a := Δ _), funext_iff, LinearMap.pi_apply, Pi.map_apply, mkQ_apply,
    Submodule.Quotient.eq]

/-- A common surjective contraction forces simultaneous lifting as
soon as there are only finitely many generators for the obstruction. -/
theorem surjective_pi_mkQ_of_finite_cokernel_of_iterate [Finite ι]
    {g : W →ₗ[R] W} (hg : Surjective g) (hp : ∀ i, Set.MapsTo g (P i) (P i))
    (he : ∀ i x, ∃ n : ℕ, g^[n] x ∈ P i)
    (hc : Module.Finite R ((∀ i, W ⧸ P i) ⧸ LinearMap.range Δ)) :
    Surjective Δ := by
  let Q : ℕ → ι → Submodule R W := fun n i ↦ (P i).comap (g ^ n)
  have hm : Monotone Q := by
    refine monotone_nat_of_le_succ fun n i x hx ↦ ?_
    change (g ^ (n + 1)) x ∈ P i
    rw [pow_succ', mul_apply_eq_comp]
    exact hp i hx
  have ht (i : ι) : ⨆ n, Q n i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨n, hn⟩ := he i x
    exact le_iSup (fun k ↦ Q k i) n (show (g ^ n) x ∈ P i by rwa [pow_apply_eq_iterate])
  obtain ⟨k, _, hk⟩ := (exists_surjective_pi_mkQ_iff_iSup hm
    (C := P) (j := 0) (by intro i; unfold Q; rw [pow_zero]; exact le_rfl)).mpr (by
      have (i : ι) : Subsingleton (W ⧸ (⨆ k, Q k i)) := by rw [ht]; infer_instance
      exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  rw [surjective_pi_mkQ_iff_exists_sub_mem] at hk ⊢
  intro x
  choose z hz using fun i ↦ hg.iterate k (x i)
  obtain ⟨y, hy⟩ := hk z
  refine ⟨(g ^ k) y, fun i ↦ ?_⟩
  have h : (g ^ k) (z i - y) ∈ P i := hy i
  rw [map_sub, pow_apply_eq_iterate, hz] at h
  exact h

end Submodule
