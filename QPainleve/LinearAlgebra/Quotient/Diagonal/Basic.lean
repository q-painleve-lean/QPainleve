/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-! # Simultaneous lifting along a family of quotient maps -/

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

/-- The diagonal and the inclusion of the intersection are exact. -/
theorem exact_subtype_pi_mkQ {M : Type*} [AddCommGroup M] [Module R M] (H : ι → Submodule R M) :
    Function.Exact (⨅ i, H i).subtype (LinearMap.pi fun i ↦ (H i).mkQ) := by
  rw [LinearMap.exact_iff, ker_pi, range_subtype]
  simp only [ker_mkQ]

/-- Above a family admitting simultaneous lifts, the intersection remembers
the order of every row. The two families may cross. -/
theorem iInf_le_iInf_iff_of_surjective_pi_mkQ (h : Surjective Δ)
    {A B : ι → Submodule R W} (ha : P ≤ A) (hb : P ≤ B) :
    (⨅ i, A i) ≤ (⨅ i, B i) ↔ A ≤ B := by
  classical
  refine ⟨fun hle i x hx ↦ ?_, fun h ↦ iInf_mono h⟩
  obtain ⟨y, hy⟩ := (surjective_pi_mkQ_iff_exists_sub_mem P).mp h
    (fun j ↦ if j = i then x else 0)
  have hi : x - y ∈ P i := by simpa using hy i
  have hm : y ∈ ⨅ j, A j := by
    refine (mem_iInf _).mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simpa using (A i).sub_mem hx (ha i hi)
    · exact ha j (by simpa [hj] using hy j)
  simpa using (B i).add_mem (hb i hi) ((mem_iInf _).mp (hle hm) i)

end Submodule

namespace LinearMap

open Submodule

/-- Surjectivity modulo each row and a simultaneous lift on the source
reduce global surjectivity to covering the target intersection. -/
theorem surjective_of_iInf_le_range {ι R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ι → Submodule R M} {Q : ι → Submodule R N} (f : M →ₗ[R] N)
    (hl : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ))
    (h : ∀ i, P i ≤ (Q i).comap f) (hsup : ∀ i, range f ⊔ Q i = ⊤)
    (hs : (⨅ i, Q i) ≤ range f) : Function.Surjective f := by
  intro y
  have he (i : ι) : ∃ x, y - f x ∈ Q i := by
    have hy : y ∈ range f ⊔ Q i := hsup i ▸ mem_top
    obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := mem_sup.mp hy
    exact ⟨x, by simpa using hz⟩
  choose x hx using he
  obtain ⟨z, hz⟩ := (surjective_pi_mkQ_iff_exists_sub_mem P).mp hl x
  have hy : y - f z ∈ ⨅ i, Q i := by
    refine (mem_iInf _).mpr fun i ↦ ?_
    have ht : f (x i - z) ∈ Q i := h i (hz i)
    simpa only [map_sub, sub_add_sub_cancel] using (Q i).add_mem (hx i) ht
  obtain ⟨w, hw⟩ := hs hy
  exact ⟨w + z, by rw [map_add, hw, sub_add_cancel]⟩

end LinearMap
