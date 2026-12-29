/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.LinearAlgebra.Dual.HalfSpace
import QPainleve.Algebra.Module.Filtration.Simultaneous.OrderedShifts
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

include ha ht in
/-- With Noetherian initial grades, one Noetherian intersection suffices for
all cuts. This does not require distinct directions or exhaustiveness. -/
theorem isNoetherian_intersectionStep_of_lattice_shifts [Finite ι]
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {b : ι → ℤ} (hb : IsNoetherian R (intersectionStep F b)) (c : ι → ℤ) :
    IsNoetherian R (intersectionStep F c) := by
  let l := b ⊓ c
  have hi (i) : IsNoetherian R ((F i (l i)).Subquotient (F i (b i))) := by
    apply isNoetherian_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) inf_le_left
    intro n _ _
    obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts ht i (hprim i) n
    exact isNoetherian_of_linearEquiv e
  have hl : IsNoetherian R (intersectionStep F l) := by
    apply (isNoetherian_iff_submodule_quotient
      ((intersectionStep F b).comap (intersectionStep F l).subtype)).mpr
    refine ⟨isNoetherian_of_linearEquiv (comapSubtypeEquivOfLe
      (antitone_intersectionStep F ha (show l ≤ b from inf_le_left))).symm, ?_⟩
    rw [intersectionStep_def, intersectionStep_def]
    exact isNoetherian_of_injective _ (Subquotient.simultaneous_injective
      (fun i ↦ F i (l i)) (fun i ↦ F i (b i)))
  exact isNoetherian_of_injective _ (inclusion_injective
    (antitone_intersectionStep F ha (show l ≤ c from inf_le_right)))

variable [Projective ℤ N]

private theorem exists_simultaneous_approximation_of_halfSpace_aux
    (s : Finset ι)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i ∈ s, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (ha : ∀ i ∈ s, Antitone (F i)) (he : ∀ i ∈ s, (⨆ n, F i n) = ⊤)
    (hf : ∀ i ∈ s, (OrzechProperty R ∧ Module.Finite R ((F i 0).Subquotient (F i 1))) ∨
      IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hinj : Set.InjOn v s) (hprim : ∀ i ∈ s, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i ∈ s, 0 < x (v i)) (c : ι → ℤ) (z : ι → M) :
    ∃ y, ∀ i ∈ s, z i - y ∈ F i (c i) := by
  obtain ⟨r, hr⟩ := Dual.exists_slope_tangent s hinj hprim x hx
  refine exists_simultaneous_approximation_of_ordered_shifts_of_finite_or_noetherian_grades
    F s ha he ?_ r ?_ c z
  · intro i hi
    have hg (n : ℤ) := nonempty_gradeEquiv_of_lattice_shifts
      (F := fun j : s ↦ F j) (v := fun j : s ↦ v j)
      (fun m ↦ by
        obtain ⟨T, hT⟩ := ht m
        exact ⟨T, fun j ↦ hT j j.property⟩) ⟨i, hi⟩ (hprim i hi) n
    rcases hf i hi with ⟨hR, h⟩ | h
    · refine Or.inl ⟨hR, fun n ↦ ?_⟩
      exact Module.Finite.equiv (hg n).some
    · exact Or.inr fun n ↦ isNoetherian_of_linearEquiv (hg n).some
  intro i hi
  obtain ⟨m, hm, hm'⟩ := hr i hi
  obtain ⟨T, hT⟩ := ht m
  refine ⟨T, fun n ↦ by rw [hT i hi, hm, add_zero], ?_⟩
  intro j hj hji hle n
  rw [hT j hj]
  exact ha j hj (add_le_add_right (Int.add_one_le_of_lt (hm' j hj hji hle)) _)

/-- On any finite set of distinct primitive vectors lying in an open half-space,
prescribed residues admit a simultaneous lift. -/
theorem exists_simultaneous_approximation_of_halfSpace [OrzechProperty R]
    (s : Finset ι)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[R] M, ∀ i ∈ s, ∀ n,
      (F i n).map T.toLinearMap = F i (n + m (v i)))
    (ha : ∀ i ∈ s, Antitone (F i)) (he : ∀ i ∈ s, (⨆ n, F i n) = ⊤)
    (hf : ∀ i ∈ s, Module.Finite R ((F i 0).Subquotient (F i 1)))
    (hinj : Set.InjOn v s) (hprim : ∀ i ∈ s, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i ∈ s, 0 < x (v i)) (c : ι → ℤ) (z : ι → M) :
    ∃ y, ∀ i ∈ s, z i - y ∈ F i (c i) :=
  exists_simultaneous_approximation_of_halfSpace_aux s ht ha he
    (fun i hi ↦ Or.inl ⟨inferInstance, hf i hi⟩) hinj hprim hx c z

include ha he ht in
/-- Noetherian initial grades and shifts by all characters of a lattice imply finite
generation of the diagonal cokernel for distinct primitive ray directions.
This allows opposite pairs and makes no assumption on the kernel. -/
theorem finite_cokernel_filtrationDiagonal_of_lattice_shifts [Finite ι]
    (hf : ∀ i, IsNoetherian R ((F i 0).Subquotient (F i 1)))
    (hinj : Function.Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1) (c : ι → ℤ) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  classical
  let := Fintype.ofFinite ι
  have hv (i) : v i ≠ 0 := by
    obtain ⟨d, hd⟩ := hprim i
    exact fun h ↦ by simp [h] at hd
  obtain ⟨x, hx⟩ := Dual.exists_forall_apply_ne_zero_of_projective ℤ hv
  obtain ⟨T, hT⟩ := ht x
  have side (m : Dual ℤ N) (l : ι → ℤ) (z : ι → M) :
      ∃ y, ∀ i, 0 < m (v i) → z i - y ∈ F i (l i) := by
    let s := Finset.univ.filter (fun i ↦ 0 < m (v i))
    simpa [s] using exists_simultaneous_approximation_of_halfSpace_aux s
      (fun d ↦ by
        obtain ⟨U, hU⟩ := ht d
        exact ⟨U, fun i _ ↦ hU i⟩)
      (fun i _ ↦ ha i) (fun i _ ↦ he i)
      (fun i _ ↦ Or.inr (hf i))
      hinj.injOn (fun i _ ↦ hprim i) (x := m) (fun i hi ↦ (Finset.mem_filter.mp hi).2) l z
  refine finite_cokernel_filtrationDiagonal_of_opposite_shifts ha he
    (b := fun i ↦ x (v i)) hx hT (side x) (by simpa using side (-x)) ?_ c
  intro i n
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts ht i (hprim i) n
  exact isNoetherian_of_linearEquiv e

end Submodule
