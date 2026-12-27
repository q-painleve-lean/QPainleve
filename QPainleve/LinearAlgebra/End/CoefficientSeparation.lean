/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Separating coefficients of an invariant submodule

Unit differences of eigenvalues suffice to
isolate coefficients by elementary elimination. An operator need only act by
the specified scalars after projection to each coefficient. The source may have
an arbitrary common kernel.
-/

public section

/-- A submodule invariant under pointwise scalar actions contains each
finitely supported vector's component separated from the rest of its support.
No centrality assumption on the scalars is needed. -/
theorem Submodule.single_mem_of_diagonal {ι J R : Type*} [Ring R]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [DecidableEq ι]
    {P : Submodule R (∀ i, V i)} {c : J → ι → R}
    (hp : ∀ j, ∀ x ∈ P, (fun i ↦ c j i • x i) ∈ P)
    {x : ∀ i, V i} (hx : x ∈ P) (i : ι) (hfin : {k | x k ≠ 0}.Finite)
    (hs : ∀ k, k ≠ i → x k ≠ 0 → ∃ j, IsUnit (c j i - c j k)) :
    Pi.single i (x i) ∈ P := by
  classical
  suffices ∀ s : Finset ι, (∀ k, k ≠ i → x k ≠ 0 → k ∈ s) → Pi.single i (x i) ∈ P from
    this hfin.toFinset (fun k _ hk ↦ hfin.mem_toFinset.mpr hk)
  clear hfin
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro h
    convert hx using 1
    funext k
    by_cases hk : k = i
    · subst k; simp
    rw [Pi.single_eq_of_ne hk, not_ne_iff.mp (fun hn ↦ Finset.notMem_empty _ (h k hk hn))]
  | @insert k s _ ih =>
    intro h
    by_cases hk : k ≠ i ∧ x k ≠ 0
    · obtain ⟨j, hu⟩ := hs k hk.1 hk.2
      let y := (fun l ↦ c j l • x l) - c j k • x
      have hy : y ∈ P := P.sub_mem (hp j x hx) (P.smul_mem _ hx)
      have hn (l) (hl : y l ≠ 0) : x l ≠ 0 := fun hzero ↦ hl (by simp [y, hzero])
      have hm := ih hy (fun l hl hl' ↦ hs l hl (hn l hl')) (fun l hl hl' ↦
        (Finset.mem_insert.mp (h l hl (hn l hl'))).resolve_left (by
          rintro rfl; exact hl' (by simp [y])))
      rw [show y i = (c j i - c j k) • x i from (sub_smul ..).symm, Pi.single_smul] at hm
      exact (P.smul_mem_iff_of_isUnit hu).mp hm
    exact ih hx hs fun l hl hn ↦ (Finset.mem_insert.mp (h l hl hn)).resolve_left
      (fun he ↦ hk (he ▸ And.intro hl hn))

namespace Module.End

variable {ι J R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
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
  have hp (j : J) : ∀ y ∈ P.map (LinearMap.pi e), (fun k ↦ c j k • y k) ∈
      P.map (LinearMap.pi e) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hP j y hy, funext fun k ↦ he j k y hy⟩
  obtain ⟨y, hy, h⟩ := Submodule.single_mem_of_diagonal hp
    (Submodule.mem_map_of_mem (f := LinearMap.pi e) hx) i hfin hs
  exact ⟨y, hy, (congrFun h i).trans (Pi.single_eq_same ..),
    fun k hk ↦ (congrFun h k).trans (Pi.single_eq_of_ne hk _)⟩

/-- An invariant submodule projects onto the full product of its coordinate
images whenever every pair of indices can be separated by one of the operators.
The operators need not commute on the ambient module. -/
theorem map_pi_eq_pi_of_separated [Finite ι]
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k)) :
    P.map (LinearMap.pi e) = Submodule.pi Set.univ (fun i ↦ P.map (e i)) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ i _
    exact ⟨x, hx, rfl⟩
  rw [← Submodule.iSup_map_single]
  refine iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hi, hz⟩ := exists_isolating_vector hP he i x hx
    (Set.toFinite _) (fun k hk _ ↦ hs i k hk)
  refine ⟨y, hy, funext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst k
    exact hi.trans (Pi.single_eq_same i _).symm
  exact (hz k hk).trans (Pi.single_eq_of_ne hk _).symm

/-- Reconstruct membership in an invariant submodule from the individual
coefficient images inside a bound containing it, provided their common
kernel inside that bound is already in the submodule. -/
theorem mem_iff_forall_mem_map_of_separated [Finite ι]
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k))
    {L : Submodule R M} (hl : P ≤ L) (hk : (⨅ i, LinearMap.ker (e i)) ⊓ L ≤ P) (x : M) :
    x ∈ P ↔ x ∈ L ∧ ∀ i, e i x ∈ P.map (e i) := by
  have h : (P.map (LinearMap.pi e)).comap (LinearMap.pi e) ⊓ L = P := by
    rw [Submodule.comap_map_eq, LinearMap.ker_pi, sup_inf_assoc_of_le _ hl, sup_eq_left.mpr hk]
  rw [map_pi_eq_pi_of_separated hP he hs, inf_comm] at h
  conv_lhs => rw [← h]
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, LinearMap.pi_apply]

end Module.End

namespace LinearMap

variable {ι J R : Type*} [Ring R] {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module R (W i)] (f : (∀ i, V i) →ₗ[R] ∀ i, W i) {c : J → ι → R}

/-- An intertwiner between scalar actions on source and target has zero entry
from `i` to `k` whenever some operator separates their two scalars. -/
theorem apply_single_eq_zero_of_intertwines [DecidableEq ι] {i k : ι}
    (hf : ∀ j (x : ∀ i, V i) l, f (fun p ↦ c j p • x p) l = c j l • f x l)
    (hs : ∃ j, Function.Injective (fun w : W k ↦ (c j i - c j k) • w)) (x : V i) :
    f (Pi.single i x) k = 0 := by
  obtain ⟨j, hj⟩ := hs
  have he := Pi.single_op (fun p (y : V p) ↦ c j p • y) (fun _ ↦ smul_zero _) i x
  have h := hf j (Pi.single i x) k
  rw [← he, Pi.single_smul, map_smul, Pi.smul_apply] at h
  exact hj (by simp only [smul_zero, sub_smul, sub_eq_zero, h])

/-- An intertwiner of separated scalar actions is precisely a coordinatewise linear
map. No choice of bases in the multiplicity spaces is necessary. -/
theorem intertwines_iff_exists_piMap [Finite ι]
    (hs : ∀ i k, k ≠ i → ∃ j, Function.Injective (fun w : W k ↦ (c j i - c j k) • w)) :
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
