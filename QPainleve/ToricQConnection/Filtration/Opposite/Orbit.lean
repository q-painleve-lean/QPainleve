/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Opposite
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Cyclic

/-! # Cyclic vectors along a pair of opposite rays -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

variable [Finite ι] {u : N} {z : M}

include hv ha he hs

/-- A common zero-step vector deep in all other rows is cyclic if nonzero.
A monomial translate can miss only one of the opposite rows. -/
theorem surjective_orbit_of_mem_opposite
    (hz : z ∈ F u 0 ⊓ F (-u) 0)
    (hd : ∀ i, v i ≠ u → v i ≠ -u → z ∈ ⨅ n, P i n) (hne : z ≠ 0) :
    Surjective fun c ↦ a c z := by
  rw [mem_inf] at hz
  have h0 (i : ι) : z ∈ P i 0 := by
    by_cases hi : v i = u
    · simpa only [← hi, hv.extend_apply] using hz.1
    by_cases hj : v i = -u
    · simpa only [← hj, hv.extend_apply] using hz.2
    exact (mem_iInf _).mp (hd i hi hj) 0
  have miss (m : Dual ℤ N) (i : ι) (hi : a (of (ofAdd m)) z ∉ P i 0) :
      (v i = u ∨ v i = -u) ∧ m (v i) < 0 := by
    constructor
    · by_contra! h
      exact hi ((mem_iInf _).mp ((he i).smul_mem_iInf m (hd i h.1 h.2)) 0)
    · by_contra! h
      have hz := mem_map_of_mem (f := a (of (ofAdd m))) (h0 i)
      rw [(he i).map_eq, zero_add] at hz
      exact hi (ha i h hz)
  refine hs.surjective_of_span_eq_top_of_forall_mem
    (TwistedMonoidAlgebra.basis K _ (orientedFactor o h q)).span_eq
    ((mem_iInf _).mpr h0) hne ?_
  intro m i
  rw [TwistedMonoidAlgebra.basis_apply]
  refine or_iff_not_imp_left.mpr fun hi j hji ↦ ?_
  by_contra hj
  obtain ⟨hi', hmi⟩ := miss m.toAdd i hi
  obtain ⟨hj', hmj⟩ := miss m.toAdd j hj
  apply hji
  apply hv
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;>
    simp only [hi', hj', map_neg] at hmi hmj ⊢ <;> omega

/-- A single proper step away from the opposite pair rules out any such
vector, since that step contains the entire monomial orbit. -/
theorem eq_zero_of_mem_opposite
    (hz : z ∈ F u 0 ⊓ F (-u) 0)
    (hd : ∀ i, v i ≠ u → v i ≠ -u → z ∈ ⨅ n, P i n)
    (hp : ∃ i, v i ≠ u ∧ v i ≠ -u ∧ ∃ n, P i n ≠ ⊤) : z = 0 := by
  by_contra hn
  obtain ⟨i, hi, hi', n, hp⟩ := hp
  have ho := surjective_orbit_of_mem_opposite hv ha he hs hz hd hn
  let L : OrientedTorus o h q →ₗ[K] M := a.toLinearMap.flip z
  apply hp
  rw [← (comap_injective_of_surjective (f := L) ho).eq_iff, comap_top,
    eq_top_iff_forall_basis_mem (TwistedMonoidAlgebra.basis K _ (orientedFactor o h q))]
  intro m
  rw [TwistedMonoidAlgebra.basis_apply]
  exact (mem_iInf _).mp ((he i).smul_mem_iInf m.toAdd (hd i hi hi')) n

end QPainleve.IntegralTorus
