/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Simultaneous.OrderedShifts
public import Mathlib.Algebra.Module.Projective
import QPainleve.LinearAlgebra.Dual.HalfSpace
import Mathlib.Order.CompleteLattice.Finset

/-! # Removing an auxiliary filtration bound in a containment test -/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a shift preserves the auxiliary filtration and raises the test
filtration, one may impose an extra bound when testing containment of
a stable submodule. Only the auxiliary filtration needs finite grades. -/
theorem inf_le_iff_le_of_shift [OrzechProperty R]
    {F G : ℤ → Submodule R M} (ha : Antitone F) (hex : ⨆ n, F n = ⊤)
    (hb : Antitone G) (hey : ⨆ n, G n = ⊤) (c d : ℤ)
    (hf : ∀ n, n < c → Module.Finite R ((F n).Subquotient (F (n + 1))))
    (T : Module.End R M) (hT : ∀ n, n ≤ c → (F n).map T = F n)
    (hG : ∀ n, n ≤ d → (G n).map T ≤ G (n + 1))
    {B : Submodule R M} (hB : B.map T ≤ B) :
    F c ⊓ B ≤ G d ↔ B ≤ G d := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ inf_le_right.trans h⟩
  let C := F c ⊔ B ⊓ G d
  have stable : C.map T ≤ C := by
    unfold C
    rw [map_sup, hT c le_rfl]
    exact sup_le_sup_left (le_inf ((map_mono inf_le_left).trans hB)
      ((map_mono inf_le_right).trans ((hG d le_rfl).trans (hb (by omega))))) _
  have aux (k : ℕ) (x : M) (hx : x ∈ B) (hg : x ∈ G (d - k)) : x ∈ C := by
    induction k generalizing x with
    | zero => exact mem_sup_right ⟨hx, by simpa using hg⟩
    | succ k ih =>
      apply mem_of_apply_mem_of_finite_grades F ha hex hf T hT stable le_sup_left
      refine ih (T x) (hB ⟨x, hx, rfl⟩) ?_
      simpa only [Nat.cast_succ, sub_add_eq_sub_sub, sub_add_cancel] using
        hG (d - ↑(k + 1 : ℕ)) (by omega) ⟨x, hg, rfl⟩
  obtain ⟨l, hl⟩ := (mem_iSup_of_directed G hb.directed_le (x := z)).mp
    (by rw [hey]; exact mem_top)
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.mp (aux (d - l).toNat z hz (hb (by omega) hl))
  exact (G d).add_mem (h ⟨hu, by simpa using B.sub_mem hz hw.1⟩) hw.2

open Module

/-- On distinct primitive rays of a half-space, to test one row
against another filtration with the same shift law, one may impose
the bounds on all other rows. No finiteness of the tested row or of
the comparison filtration is needed. -/
theorem iInf_le_iff_le_of_halfSpace [OrzechProperty R]
    {ι N : Type*} [AddCommGroup N] [Projective ℤ N] {v : ι → N}
    {P : ι → ℤ → Submodule R M} {G : ℤ → Submodule R M} {i : ι}
    (s : Finset ι) (hi : i ∈ s) (hinj : Set.InjOn v s)
    (hu : ∀ j ∈ s, ∃ d : Dual ℤ N, d (v j) = 1)
    (x : Dual ℤ N) (hx : ∀ j ∈ s, 0 < x (v j))
    (ha : ∀ j ∈ s, Antitone (P j)) (hex : ∀ j ∈ s, j ≠ i → ⨆ n, P j n = ⊤)
    (hb : Antitone G) (hey : ⨆ n, G n = ⊤) (c : ι → ℤ) (d : ℤ)
    (hf : ∀ j ∈ s, j ≠ i → ∀ n, n < c j → Module.Finite R ((P j n).Subquotient (P j (n + 1))))
    (ht : ∀ m : Dual ℤ N, ∃ T : Module.End R M,
      (∀ j ∈ s, ∀ n, (P j n).map T = P j (n + m (v j))) ∧
      ∀ n, (G n).map T ≤ G (n + m (v i))) :
    (⨅ j ∈ s, P j (c j)) ≤ G d ↔ P i (c i) ≤ G d := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji, m, hm, hpos⟩ := Dual.exists_exposed_ne s hinj hu x hx hi h
      obtain ⟨T, hT, hG⟩ := ht m
      have stable : (⨅ k ∈ s.erase j, P k (c k)).map T ≤ ⨅ k ∈ s.erase j, P k (c k) := by
        refine le_iInf fun k ↦ le_iInf fun hk ↦ (map_mono (iInf₂_le k hk)).trans ?_
        obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
        rw [hT k hks]
        exact ha k hks (le_add_of_nonneg_right (hpos k hks hkj).le)
      have he : (⨅ k ∈ s, P k (c k)) = P j (c j) ⊓ ⨅ k ∈ s.erase j, P k (c k) := by
        conv_lhs => rw [← Finset.insert_erase hj]
        rw [Finset.iInf_insert]
      rw [he, inf_le_iff_le_of_shift (ha j hj) (hex j hj hji) hb hey (c j) d (hf j hj hji)
        T (fun n _ ↦ by rw [hT j hj, hm, add_zero])
        (fun n _ ↦ (hG n).trans (hb (add_le_add_right (hpos i hi hji.symm) _))) stable]
      have sub := Finset.erase_subset j s
      refine ih (s.erase j) (Finset.erase_ssubset hj) (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        (hinj.mono sub) (fun k hk ↦ hu k (sub hk)) (fun k hk ↦ hx k (sub hk))
        (fun k hk ↦ ha k (sub hk)) (fun k hk ↦ hex k (sub hk)) (fun k hk ↦ hf k (sub hk)) ?_
      intro l
      obtain ⟨U, hU, hG⟩ := ht l
      exact ⟨U, fun k hk ↦ hU k (sub hk), hG⟩
    · have he : s = {i} := by
        ext j
        rw [Finset.mem_singleton]
        exact ⟨fun hj ↦ Classical.byContradiction fun hji ↦ h ⟨j, hj, hji⟩, by rintro rfl; exact hi⟩
      simp [he]

end Submodule
