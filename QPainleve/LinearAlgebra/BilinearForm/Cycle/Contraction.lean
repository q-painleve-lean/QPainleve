/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.NegOneProjection
public import Mathlib.Algebra.GCDMonoid.Finset
public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic
public import QPainleve.Data.ZMod.CyclicOrder
import TauCeti.Data.ZMod.Induction

/-!
# Contracting a cycle with a positive null combination

At the end of a run of maximal coefficients the component has square `-1`.
Projecting the other classes along this vector preserves the weighted sum and
the two cyclic incidences. The final coefficient is the gcd of the input weights.
A digon contracts to a singleton with two self-incidences.
-/

public section

open LinearMap (BilinForm)
open ZMod (skip skip_ne range_skip skip_incidence survivingIndices)
open TauCeti (cyclicLaplacian)

namespace LinearMap.BilinForm

variable {n : ℕ} [hn : NeZero n] {M : Type*} [AddCommGroup M]
  {B : BilinForm ℤ M} {D : ZMod n → M} {w : ZMod n → ℕ}

section General

variable {R : Type*} [CommRing R] [Module R M] {B : BilinForm R M}

/-- Contracting a vertex of square `-1` preserves both cyclic incidences. -/
theorem HasCyclePairings.contract_pairings {D : ZMod (n + 1) → M} (h : HasCyclePairings B D)
    (k : ZMod (n + 1)) (hk : B (D k) (D k) = -1) :
    HasCyclePairings B (fun i : ZMod n ↦ B.projectOffNegOne (D k) (D (skip k i))) := by
  rw [hasCyclePairings_iff] at h ⊢
  intro i j hij
  rw [B.projectOffNegOne_pairing _ _ hk, h _ _ ((skip k).injective.ne hij),
    h _ _ (skip_ne k i), h _ _ (skip_ne k j).symm,
    ← skip_incidence k i j, ← skip_incidence k j i]
  have hi := (skip k).injective.ne hij
  have h₁ : (if k = skip k i + 1 then (1 : R) else 0) *
      (if k = skip k j + 1 then 1 else 0) = 0 := by
    split_ifs <;> grind
  have h₂ : (if skip k i = k + 1 then (1 : R) else 0) *
      (if skip k j = k + 1 then 1 else 0) = 0 := by
    split_ifs <;> grind
  rw [add_mul, mul_add, mul_add, h₁, h₂]
  ring

/-- The weighted sum is unchanged after one contraction and cyclic reindexing. -/
theorem HasCyclePairings.sum_skip {D : ZMod (n + 1) → M} {w : ZMod (n + 1) → R}
    (h : HasCyclePairings B D) (hnull : ∀ i, B (D i) (∑ j, w j • D j) = 0)
    (k : ZMod (n + 1)) (hk : B (D k) (D k) = -1) :
    ∑ i : ZMod n, w (skip k i) • B.projectOffNegOne (D k) (D (skip k i)) =
      ∑ i, w i • D i := by
  rw [hasCyclePairings_iff] at h
  let P := B.projectOffNegOne (D k)
  have he : B (∑ j, w j • D j) (D k) = 0 := by
    rw [← hnull k, BilinForm.sum_left, BilinForm.sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · simp [hi]
    rw [map_smul, LinearMap.smul_apply, map_smul, h i k hi, h k i (Ne.symm hi), add_comm]
  have hP : P (∑ i, w i • D i) = ∑ i, w i • D i := by
    dsimp only [P]
    rw [BilinForm.projectOffNegOne_apply, he, zero_smul, add_zero]
  have hsum : ∑ i : ZMod n, w (skip k i) • D (skip k i) =
      ∑ j ∈ Finset.univ.erase k, w j • D j := by
    simp only [ZMod.skip_apply]
    rw [Finset.sum_subtype _ (p := fun j ↦ j ≠ k) (by simp)]
    exact Equiv.sum_comp (survivingIndices k) (fun j ↦ w j.val • D j.val)
  have hh := Finset.sum_erase_add Finset.univ (fun j ↦ w j • D j) (Finset.mem_univ k)
  rw [← hsum] at hh
  have hc : P (D k) = 0 := by simp [P, hk]
  have hm := congrArg P hh
  rw [hP, map_add, map_smul, hc, smul_zero, add_zero, map_sum] at hm
  simpa only [map_smul] using hm

end General

variable (h : HasCyclePairings B D)

include h in
/-- At the last occurrence in a run of maximal weights the component has
square `-1` and its weight is the sum of the adjacent weights. -/
theorem HasCyclePairings.exists_maximal_neg_one
    (hw : ∀ i, 0 < w i) (hnull : ∀ i, B (D i) (∑ j, w j • D j) = 0)
    (hne : ¬ ∀ i j, w i = w j) :
    ∃ k, (∀ i, w i ≤ w k) ∧ w (k + 1) < w k ∧ B (D k) (D k) = -1 ∧
      w k = w (k - 1) + w (k + 1) := by
  let A := {i | ∀ j, w j ≤ w i}
  have hA : A.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    exact ⟨k, fun j ↦ hk j (Finset.mem_univ _)⟩
  have hn : A ≠ Set.univ := by
    intro he
    have hc (i : ZMod n) : ∀ j, w j ≤ w i := show i ∈ A from he.symm ▸ Set.mem_univ i
    exact hne fun i j ↦ le_antisymm (hc j i) (hc i j)
  obtain ⟨k, hk, hnext⟩ := ZMod.exists_mem_add_one_notMem hA hn
  have hmax : ∀ i, w i ≤ w k := hk
  have hlt : w (k + 1) < w k :=
    lt_of_not_ge fun he ↦ hnext fun i ↦ le_trans (hmax i) he
  have hne : k ≠ k + 1 := fun he ↦ hlt.ne (congrArg w he.symm)
  have hrow := hnull k
  have hh := h.pairing_sum_smul (fun j ↦ (w j : ℤ)) k
  have he : k ≠ k - 1 := by rw [ne_eq, eq_sub_iff_add_eq]; exact Ne.symm hne
  simp only [Nat.cast_smul_eq_nsmul, TauCeti.cyclicLaplacian_apply, ite_true,
    ite_eq_right hne, ite_eq_right he, sub_zero] at hh
  rw [hh, add_mul, add_sub_assoc, ← add_sub_assoc, mul_comm (B (D k) (D k))] at hrow
  have hm : (w k : ℤ) * B (D k) (D k) + w (k - 1) + w (k + 1) = 0 := by omega
  have hs : B (D k) (D k) = -1 := by
    have hpos : (0 : ℤ) < w k := by exact_mod_cast hw k
    have hneg := hw (k + 1)
    have hprev := hmax (k - 1)
    by_contra he
    rcases lt_or_gt_of_ne he with hh | hh
    · have hmul := mul_le_mul_of_nonneg_left (show B (D k) (D k) ≤ -2 by omega) hpos.le
      omega
    · have hmul := mul_nonneg hpos.le (show 0 ≤ B (D k) (D k) by omega)
      omega
  rw [hs, mul_neg_one] at hm
  exact ⟨k, hmax, hlt, hs, by omega⟩

include h hn in
/-- Contract all classes with coefficient greater than the gcd, each at the moment it
has square `-1`. The uncontracted labels index a reduced cycle of the same
support. The original weighted class equals the gcd times the surviving total.
The terminal Gram matrix includes the singleton and digon multiplicities. -/
theorem HasCyclePairings.exists_contraction_to_constant
    (hw : ∀ i, 0 < w i) (hnull : ∀ i, B (D i) (∑ j, w j • D j) = 0) :
    ∃ (l : List (ZMod n)) (m : ℕ) (_ : NeZero m) (e : ZMod m ↪ ZMod n),
      l.Nodup ∧ (∀ i, i ∈ l ↔ Finset.univ.gcd w < w i) ∧
      Set.range e = {i | w i = Finset.univ.gcd w} ∧
      (StrictMono fun j : Fin m ↦ (e (ZMod.finEquiv m j) - e 0).val) ∧
      (∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1) ∧
      let F := fun j ↦ B.projectOffNegOnes (l.map D) (D (e j))
      ∑ i, w i • D i = Finset.univ.gcd w • ∑ j, F j ∧
      (Matrix.of fun i j ↦ B (F i) (F j)) = -cyclicLaplacian m ℤ := by
  revert hn
  induction n with
  | zero => intro hn; exact (NeZero.ne 0 rfl).elim
  | succ n ih =>
    intro _ hnull
    by_cases hc : ∀ i j, w i = w j
    · have hwg (i) : w i = Finset.univ.gcd w := by
        apply Nat.dvd_antisymm _ (Finset.gcd_dvd (Finset.mem_univ _))
        exact Finset.dvd_gcd fun j _ ↦ (hc i j).symm ▸ dvd_refl _
      refine ⟨[], _, inferInstance, Function.Embedding.refl _, List.nodup_nil,
        by simp [hwg], by ext; simp [hwg, Set.mem_range], ?_, by simp, ?_⟩
      · intro i j hij
        simpa [ZMod.finEquiv_apply, ZMod.val_natCast_of_lt i.isLt,
          ZMod.val_natCast_of_lt j.isLt] using hij
      · simp only [List.map_nil, BilinForm.projectOffNegOnes_nil, LinearMap.id_apply,
          Function.Embedding.refl_apply]
        have hδ : ∑ j, w j • D j = Finset.univ.gcd w • ∑ j, D j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hwg j]
        refine ⟨hδ, h.gram_eq_neg_cyclicLaplacian_iff.mpr fun j ↦ ?_⟩
        have hpos : Finset.univ.gcd w ≠ 0 := by rw [← hwg 0]; exact (hw 0).ne'
        have hh := hnull j
        rw [hδ, map_nsmul, nsmul_eq_zero_iff_right hpos] at hh
        exact hh
    obtain ⟨k, _, hlt, hk, hsum⟩ := h.exists_maximal_neg_one hw hnull hc
    have hne : n ≠ 0 := by
      rintro rfl
      exact hc fun i j ↦ congrArg w (@Subsingleton.elim _ (ZMod.subsingleton_iff.mpr rfl) i j)
    let : NeZero n := ⟨hne⟩
    let f := skip k
    let C : ZMod n → M := fun i ↦ B.projectOffNegOne (D k) (D (f i))
    have he : ∑ i, (w ∘ f) i • C i = ∑ i, w i • D i := by
      simpa only [Nat.cast_smul_eq_nsmul, Function.comp_apply, f, C, ZMod.skip_apply] using
        h.sum_skip (w := fun i ↦ (w i : ℤ))
        (by simpa only [Nat.cast_smul_eq_nsmul] using hnull) k hk
    have hn' (i) : B (C i) (∑ j, (w ∘ f) j • C j) = 0 := by
      rw [he]
      simp only [C, BilinForm.projectOffNegOne_apply, BilinForm.add_left, BilinForm.smul_left,
        hnull, mul_zero, add_zero]
    have hrange (i) : i ∈ Set.range f ↔ i ≠ k := by
      change i ∈ Set.range (skip k) ↔ _
      rw [range_skip]
      exact Iff.rfl
    have hg : Finset.univ.gcd (fun i ↦ w (f i)) = Finset.univ.gcd w := by
      refine Nat.dvd_antisymm ?_ (Finset.dvd_gcd fun j _ ↦ Finset.gcd_dvd (Finset.mem_univ (f j)))
      have hd (i) (hi : i ≠ k) : Finset.univ.gcd (w ∘ f) ∣ w i := by
        obtain ⟨j, rfl⟩ := (hrange i).mpr hi
        exact Finset.gcd_dvd (Finset.mem_univ j)
      apply Finset.dvd_gcd
      intro i _
      by_cases hi : i = k
      · have hk' : k + 1 ≠ k := fun he ↦ hlt.ne (congrArg w he)
        have hp : k - 1 ≠ k := by rw [ne_eq, sub_eq_iff_eq_add]; exact Ne.symm hk'
        rw [hi, hsum]
        exact dvd_add (hd _ hp) (hd _ hk')
      exact hd i hi
    obtain ⟨l, m, hm, e, hl, hmem, hr, hmono, hsq, hδ, hgram⟩ :=
      ih (h.contract_pairings k hk) (fun i ↦ hw (f i)) hn'
    have hf (i) : f i = skip k i := rfl
    have hfk (i) : f i ≠ k := skip_ne k i
    have hk' : Finset.univ.gcd w < w k :=
      lt_of_le_of_lt (Nat.le_of_dvd (hw _) (Finset.gcd_dvd (Finset.mem_univ _))) hlt
    rw [hg] at hmem hr hδ
    refine ⟨k :: l.map f, m, hm, e.trans f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hl.map f.injective, hfk]
    · intro i
      by_cases hi : i = k
      · simp [hi, hk']
      have hm := (hrange i).mpr hi
      obtain ⟨j, rfl⟩ := hm
      simp [hfk, f.injective.eq_iff, hmem]
    · change Set.range (f ∘ e) = _
      rw [Set.range_comp, hr]
      refine Set.image_preimage_eq_of_subset (f := f) (s := {i | w i = Finset.univ.gcd w}) ?_
      intro i hi
      have hh : w i = Finset.univ.gcd w := hi
      exact (hrange i).mpr fun hij ↦ hk'.ne (hh.symm.trans (congrArg w hij))
    · exact ZMod.strictMono_val_sub_skip k e hmono
    · simp only [List.map_cons, List.map_map, BilinForm.orthogonalizeNegOnes_cons, List.mem_cons,
        forall_eq_or_imp]
      exact ⟨hk, hsq⟩
    · rw [← he]
      simpa only [C, hf, List.map_cons, List.map_map, BilinForm.projectOffNegOnes_cons,
        LinearMap.comp_apply, Function.comp_def, Function.Embedding.trans_apply] using hδ
    · simpa only [C, hf, List.map_cons, List.map_map, BilinForm.projectOffNegOnes_cons,
        LinearMap.comp_apply, Function.comp_def, Function.Embedding.trans_apply] using hgram

end LinearMap.BilinForm
