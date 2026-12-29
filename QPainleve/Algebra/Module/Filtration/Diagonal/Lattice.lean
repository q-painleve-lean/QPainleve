/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import TauCeti.Algebra.Module.Primitive.Basic
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.Module.Filtration.Simultaneous.Lattice
import QPainleve.Algebra.Module.Filtration.Diagonal.OppositeShifts

/-!
# Approximation for filtrations shifted by lattice characters

On either open half-space integral tangent forms supply the ordered shifts.
A form transverse to the entire family then compares these two solutions.
No commutation relation between the shifts is required.
-/

public section

namespace Submodule

open Module

variable {ι N R M : Type*} [AddCommGroup N] [Ring R]
    [AddCommGroup M] [Module R M] {v : ι → N} {F : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i n, (F i n).map T.toLinearMap = F i (n + m (v i)))

include ha in
/-- With Noetherian initial grades, one Noetherian intersection suffices for
all cuts. This does not require distinct directions or exhaustiveness. -/
theorem isNoetherian_intersectionStep_of_lattice_shifts [Finite ι]
    (hs : ∀ i (m : Dual ℤ N), ∃ T : M ≃ₗ[R] M, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {b : ι → ℤ} (hb : IsNoetherian R (intersectionStep F b)) (c : ι → ℤ) :
    IsNoetherian R (intersectionStep F c) := by
  apply isNoetherian_intersectionStep_of_grades ha hb
  intro i n _ _
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts
    (F := F i) (hs i) (hprim i) n
  exact isNoetherian_of_linearEquiv e

variable [Projective ℤ N]

include ha he ht in
private theorem finite_cokernel_filtrationDiagonal_of_halfSpace [Finite ι]
    (hf : ∀ i, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hs : ∀ (s : Finset ι) (m : Dual ℤ N), (∀ i ∈ s, 0 < m (v i)) →
      ∀ (l : ι → ℤ) (z : ι → M), ∃ y, ∀ i ∈ s, z i - y ∈ F i (l i))
    (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1) (c : ι → ℤ) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  classical
  let := Fintype.ofFinite ι
  have hv (i) : v i ≠ 0 := TauCeti.IsPrimitive.ne_zero (TauCeti.isPrimitive_def.mpr (hprim i))
  obtain ⟨x, hx⟩ := Dual.exists_forall_apply_ne_zero_of_projective ℤ hv
  obtain ⟨T, hT⟩ := ht x
  have side (m : Dual ℤ N) (l : ι → ℤ) (z : ι → M) :
      ∃ y, ∀ i, 0 < m (v i) → z i - y ∈ F i (l i) := by
    let s := Finset.univ.filter (fun i ↦ 0 < m (v i))
    simpa [s] using hs s m (fun i hi ↦ (Finset.mem_filter.mp hi).2) l z
  have hg (i) (n : ℤ) : Module.Finite R ((F i n).Subquotient (F i (n + 1))) := by
    obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts
      (F := F i) (fun m ↦ (ht m).imp fun _ h ↦ h i) (hprim i) n
    have := hf i
    exact Module.Finite.equiv e
  exact finite_cokernel_filtrationDiagonal_of_opposite_shifts ha he
    (b := fun i ↦ x (v i)) hx hT (side x) c (by simpa using side (-x) c)
    (fun i _ n _ ↦ hg i n) (fun i _ n _ _ ↦ hg i n)

include ha he ht in
/-- Lattice shifts give a finite diagonal cokernel for distinct primitive rays
with finite initial grades over an Orzech ring, allowing opposite pairs. -/
theorem finite_cokernel_filtrationDiagonal_of_lattice_shifts [OrzechProperty R] [Finite ι]
    (hf : ∀ i, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1) (c : ι → ℤ) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  refine finite_cokernel_filtrationDiagonal_of_halfSpace ha he ht hf ?_ hprim c
  intro s m hm
  exact exists_simultaneous_approximation_of_halfSpace s
    (fun d ↦ (ht d).imp fun _ h i _ ↦ h i)
    (fun i _ ↦ ha i) (fun i _ ↦ he i)
    (fun i _ ↦ hf i)
    hinj.injOn (fun i _ ↦ hprim i) (x := m) hm

include ha he ht in
/-- Lattice shifts give a finite diagonal cokernel for distinct primitive rays
with Noetherian initial grades, allowing opposite pairs. -/
theorem finite_cokernel_filtrationDiagonal_of_lattice_shifts_of_noetherian_grades [Finite ι]
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1) (c : ι → ℤ) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  refine finite_cokernel_filtrationDiagonal_of_halfSpace ha he ht
    (fun i ↦ by have := hf i; infer_instance) ?_ hprim c
  intro s m hm
  exact exists_simultaneous_approximation_of_halfSpace_of_noetherian_grades s
    (fun d ↦ (ht d).imp fun _ h i _ ↦ h i)
    (fun i _ ↦ ha i) (fun i _ ↦ he i)
    (fun i _ ↦ hf i)
    hinj.injOn (fun i _ ↦ hprim i) (x := m) hm

end Submodule
