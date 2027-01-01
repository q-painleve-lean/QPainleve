/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Simultaneous.OrderedShifts
public import QPainleve.LinearAlgebra.Dual.HalfSpace
import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-! # Simultaneous approximation in an open half-space of lattice directions -/

public section

namespace Submodule

open Module

variable {ι N R M : Type*} [AddCommGroup N] [Projective ℤ N] [Ring R]
    [AddCommGroup M] [Module R M] {v : ι → N} {F : ι → ℤ → Submodule R M}

private theorem exists_ordered_shifts_of_halfSpace
    (s : Finset ι)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i ∈ s, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (ha : ∀ i ∈ s, Antitone (F i))
    (hinj : Set.InjOn v s) (hprim : ∀ i ∈ s, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i ∈ s, 0 < x (v i)) (c : ι → ℤ) :
    ∃ r : ι → ℚ, ∀ i ∈ s, ∃ T : Module.End R M, (∀ n, n ≤ c i → (F i n).map T = F i n) ∧
      ∀ j ∈ s, j ≠ i → r j ≤ r i → ∀ n, n ≤ c j → (F j n).map T ≤ F j (n + 1) := by
  obtain ⟨r, hr⟩ := Dual.exists_slope_tangent s hinj hprim x hx
  refine ⟨r, ?_⟩
  intro i hi
  obtain ⟨m, hm, hm'⟩ := hr i hi
  obtain ⟨T, hT⟩ := ht m
  refine ⟨T.toLinearMap, fun n _ ↦ by rw [hT i hi, hm, add_zero], ?_⟩
  intro j hj hji hle n _
  rw [hT j hj]
  exact ha j hj (add_le_add_right (Int.add_one_le_of_lt ((hm' j hj hji).1 hle)) _)

/-- Distinct primitive vectors in an open half-space admit simultaneous lifts
of prescribed residues for filtrations with finite initial grades over an Orzech ring. -/
theorem exists_simultaneous_approximation_of_halfSpace [OrzechProperty R]
    (s : Finset ι)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i ∈ s, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (ha : ∀ i ∈ s, Antitone (F i)) (he : ∀ i ∈ s, (⨆ n, F i n) = ⊤)
    (hf : ∀ i ∈ s, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hinj : Set.InjOn v s) (hprim : ∀ i ∈ s, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i ∈ s, 0 < x (v i)) (c : ι → ℤ) (z : ι → M) :
    ∃ y, ∀ i ∈ s, z i - y ∈ F i (c i) := by
  obtain ⟨r, hr⟩ := exists_ordered_shifts_of_halfSpace s ht ha hinj hprim hx c
  refine exists_simultaneous_approximation_of_ordered_shifts_of_finite_grades
    F s ha he c ?_ r hr z
  intro i hi n _
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts
    (F := F i) (fun m ↦ (ht m).imp fun _ h ↦ h i hi) (hprim i hi) n
  have := hf i hi
  exact Module.Finite.equiv e

/-- Distinct primitive vectors in an open half-space admit simultaneous lifts
of prescribed residues for filtrations with Noetherian initial grades. -/
theorem exists_simultaneous_approximation_of_halfSpace_of_noetherian_grades
    (s : Finset ι)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i ∈ s, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (ha : ∀ i ∈ s, Antitone (F i)) (he : ∀ i ∈ s, (⨆ n, F i n) = ⊤)
    (hf : ∀ i ∈ s, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hinj : Set.InjOn v s) (hprim : ∀ i ∈ s, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i ∈ s, 0 < x (v i)) (c : ι → ℤ) (z : ι → M) :
    ∃ y, ∀ i ∈ s, z i - y ∈ F i (c i) := by
  obtain ⟨r, hr⟩ := exists_ordered_shifts_of_halfSpace s ht ha hinj hprim hx c
  refine exists_simultaneous_approximation_of_ordered_shifts_of_noetherian_grades
    F s ha he c ?_ r hr z
  intro i hi n _
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts
    (F := F i) (fun m ↦ (ht m).imp fun _ h ↦ h i hi) (hprim i hi) n
  have := hf i hi
  exact isNoetherian_of_linearEquiv e

end Submodule
