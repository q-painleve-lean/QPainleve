/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Separating coefficients of an invariant submodule

Over a commutative ring the differences of eigenvalues need to be units to
isolate coefficients by elementary elimination. An operator need only act by
the specified scalars after projection to each coefficient. The source may have
an arbitrary common kernel.
-/

public section

namespace Module.End

variable {ι J R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {e : ∀ i, M →ₗ[R] V i} {D : J → Module.End R M} {c : J → ι → R}
    {P : Submodule R M}
    (hP : ∀ j, ∀ x ∈ P, D j x ∈ P)
    (he : ∀ j i, ∀ x ∈ P, e i (D j x) = c j i • e i x)

include hP he

/-- Separate one coefficient by subtracting scalar multiples of the identity from
the operators. Different competing indices can be excluded by different operators.
All coefficient zeros of the input are preserved. -/
theorem exists_isolating_vector (i : ι) (x : M) (hx : x ∈ P)
    (hfin : {k | e k x ≠ 0}.Finite)
    (hs : ∀ k, k ≠ i → e k x ≠ 0 → ∃ j, IsUnit (c j i - c j k)) :
    ∃ y ∈ P, e i y = e i x ∧ ∀ k, k ≠ i → e k y = 0 := by
  classical
  have aux (s : Finset ι) (h : ∀ k ∈ s, k ≠ i → e k x ≠ 0 → ∃ j, IsUnit (c j i - c j k)) :
      ∃ y ∈ P, e i y = e i x ∧ ∀ k, k ≠ i → k ∈ s ∨ e k x = 0 → e k y = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, rfl, fun k _ hk ↦ hk.resolve_left (Finset.notMem_empty _)⟩
    | @insert k s _ ih =>
      obtain ⟨y, hy, hi, hz⟩ := ih (fun l hl ↦ h l (Finset.mem_insert_of_mem hl))
      by_cases hk : k ≠ i ∧ e k x ≠ 0
      · obtain ⟨j, u, hu⟩ := h k (Finset.mem_insert_self ..) hk.1 hk.2
        refine ⟨u⁻¹.val • (D j y - c j k • y),
          P.smul_mem _ (P.sub_mem (hP j _ hy) (P.smul_mem _ hy)), ?_, ?_⟩
        · rw [map_smul, map_sub, he j i y hy, map_smul, ← sub_smul, ← hu,
            ← mul_smul, Units.inv_mul, one_smul, hi]
        intro l hl hzero
        rw [map_smul, map_sub, he j l y hy, map_smul]
        by_cases hlk : l = k
        · subst l
          rw [sub_self, smul_zero]
        rw [hz l hl (by simpa [hlk] using hzero), smul_zero, smul_zero, sub_zero, smul_zero]
      · refine ⟨y, hy, hi, fun l hl hzero ↦ hz l hl ?_⟩
        rcases hzero with hzero | hzero
        · rcases Finset.mem_insert.mp hzero with rfl | hl'
          · exact Or.inr (by by_contra hn; exact hk ⟨hl, hn⟩)
          exact Or.inl hl'
        exact Or.inr hzero
  obtain ⟨y, hy, hi, hz⟩ := aux hfin.toFinset (fun k _ ↦ hs k)
  exact ⟨y, hy, hi, fun k hk ↦ hz k hk (by simp [em'])⟩

/-- An invariant submodule projects onto the full product of its coordinate
images whenever every pair of indices can be separated by one of the operators.
The operators need not commute on the ambient module. -/
theorem map_pi_eq_pi_of_separated [Finite ι]
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k)) :
    P.map (LinearMap.pi e) = Submodule.pi Set.univ (fun i ↦ P.map (e i)) := by
  classical
  let _ := Fintype.ofFinite ι
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun i _ ↦ ⟨x, hx, rfl⟩
  intro hv
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨x, hx, hxi⟩ := hv i (Set.mem_univ _)
  obtain ⟨y, hy, hi, hz⟩ := exists_isolating_vector hP he i x hx
    (Set.toFinite _) (fun k hk _ ↦ hs i k hk)
  refine ⟨y, hy, funext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst k
    exact (hi.trans hxi).trans (Pi.single_eq_same i _).symm
  exact (hz k hk).trans (Pi.single_eq_of_ne hk _).symm

/-- Reconstruct membership in an invariant submodule from the individual
coefficient images whenever it contains their joint kernel. -/
theorem mem_iff_forall_mem_map_of_separated [Finite ι]
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k))
    (hk : ⨅ i, LinearMap.ker (e i) ≤ P) (x : M) :
    x ∈ P ↔ ∀ i, e i x ∈ P.map (e i) := by
  have h := Submodule.comap_map_eq (LinearMap.pi e) P
  rw [map_pi_eq_pi_of_separated hP he hs, LinearMap.ker_pi, sup_eq_left.mpr hk] at h
  conv_lhs => rw [← h]
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    LinearMap.pi_apply]

end Module.End

namespace LinearMap

variable {ι J R : Type*} [CommRing R] {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module R (W i)] (f : (∀ i, V i) →ₗ[R] ∀ i, W i) {c : J → ι → R}

/-- An intertwiner between scalar actions on source and target has zero entry
from `i` to `k` whenever some operator separates their two scalars. -/
theorem apply_single_eq_zero_of_intertwines [DecidableEq ι] {i k : ι}
    (hf : ∀ j (x : ∀ i, V i) l, f (fun p ↦ c j p • x p) l = c j l • f x l)
    (hs : ∃ j, IsUnit (c j i - c j k)) (x : V i) :
    f (Pi.single i x) k = 0 := by
  obtain ⟨j, hj⟩ := hs
  have he : (fun p ↦ c j p • (Pi.single i x : ∀ i, V i) p) =
      c j i • (Pi.single i x : ∀ i, V i) := by
    funext p
    by_cases h : p = i
    · subst p
      rfl
    simp [Pi.single_eq_of_ne h]
  have h := hf j (Pi.single i x) k
  rw [he, map_smul, Pi.smul_apply] at h
  exact hj.smul_left_cancel.mp (by rw [smul_zero, sub_smul, sub_eq_zero, h])

/-- An intertwiner of separated scalar actions is precisely a coordinatewise linear
map. No choice of bases in the multiplicity spaces is necessary. -/
theorem intertwines_iff_exists_piMap [Finite ι]
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k)) :
    (∀ j (x : ∀ i, V i) k, f (fun i ↦ c j i • x i) k = c j k • f x k) ↔
      ∃ g : ∀ i, V i →ₗ[R] W i, f = piMap g := by
  classical
  constructor
  · intro hf
    let _ := Fintype.ofFinite ι
    refine ⟨fun i ↦ (proj i).comp (f.comp (single R V i)), ?_⟩
    refine LinearMap.pi_ext fun i x ↦ funext fun k ↦ ?_
    by_cases h : k = i
    · subst k
      simp
    rw [apply_single_eq_zero_of_intertwines f hf (hs i k h)]
    simp [Pi.single_eq_of_ne h]
  · rintro ⟨g, rfl⟩ j x k
    exact map_smul (g k) (c j k) (x k)

end LinearMap
