/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.NegOneProjection
public import Mathlib.Algebra.GCDMonoid.Finset
public import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Induction
import TauCeti.Data.ZMod.Periodic

/-!
# Contracting a cycle with a positive null combination

At the end of a run of maximal coefficients the component has square `-1`.
Removing it and projecting the other classes preserves the weighted sum and
the two cyclic incidences. In particular a digon contracts to a single vertex
with two self-incidences.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {n : ℕ} [hn : NeZero n] {M : Type*} [AddCommGroup M]
  {B : BilinForm ℤ M} {D : ZMod n → M} {w : ZMod n → ℕ}

private def skip (k : ZMod (n + 1)) (i : ZMod n) : ZMod (n + 1) :=
  k + ((i.val + 1 : ℕ) : ZMod (n + 1))

private theorem skip_ne (k : ZMod (n + 1)) (i : ZMod n) : skip k i ≠ k := by
  have hi := i.val_lt
  rw [skip, ne_eq, add_eq_left, ← ZMod.val_eq_zero,
    ZMod.val_natCast_of_lt (by omega : i.val + 1 < n + 1)]
  omega

private theorem skip_injective (k : ZMod (n + 1)) : Function.Injective (skip k) := by
  intro i j h
  simp only [skip, add_right_inj] at h
  apply ZMod.val_injective
  exact Nat.add_right_cancel (CharP.natCast_injOn_Iio (ZMod (n + 1)) (n + 1)
    (Nat.succ_lt_succ i.val_lt) (Nat.succ_lt_succ j.val_lt) h)

private theorem range_skip (k : ZMod (n + 1)) :
    Set.range (skip k) = {j | j ≠ k} := by
  ext j
  refine ⟨by rintro ⟨i, rfl⟩; exact skip_ne k i, fun hj ↦ ?_⟩
  have h := (j - k).val_lt
  have hp := mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr hj)
  refine ⟨((j - k).val - 1 : ℕ), ?_⟩
  rw [skip, ZMod.val_natCast_of_lt (by omega), Nat.sub_add_cancel (by omega),
    ZMod.natCast_zmod_val, add_sub_cancel]

private theorem skip_next (k : ZMod (n + 1)) (i : ZMod n) :
    skip k (i + 1) = if skip k i + 1 = k then k + 1 else skip k i + 1 := by
  have hi := i.val_lt
  have hm := NeZero.pos n
  rcases i.val_add_one_eq_or with h | h
  · have hlt : i.val + 1 + 1 < n + 1 := by have := (i + 1).val_lt; omega
    have hh : skip k i + 1 ≠ k := by
      rw [skip, add_assoc, ← Nat.cast_add_one, ne_eq, add_eq_left]
      rw [← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hlt]
      omega
    rw [ite_eq_right hh, skip, skip, h, Nat.cast_add_one (i.val + 1), add_assoc]
  · have he : i.val + 1 = n := by omega
    have hz : (i + 1).val = 0 := by omega
    have hh : skip k i + 1 = k := by
      rw [skip, add_assoc, ← Nat.cast_add_one, he, ZMod.natCast_self, add_zero]
    rw [ite_eq_left hh, skip, hz]
    simp

private theorem skip_incidence (k : ZMod (n + 1)) (i j : ZMod n) :
    (if skip k j = skip k i + 1 then (1 : ℤ) else 0) +
      (if k = skip k i + 1 then 1 else 0) * (if skip k j = k + 1 then 1 else 0) =
        if j = i + 1 then 1 else 0 := by
  simp only [← (skip_injective k).eq_iff (a := j) (b := i + 1), skip_next]
  by_cases h : skip k i + 1 = k
  · simp [h, skip_ne]
  · simp [h, Ne.symm h]

/-- Boundary classes with the cyclic incidences away from the diagonal.
Count both incidences when there are two classes. -/
def HasCyclePairings (B : BilinForm ℤ M) (D : ZMod n → M) : Prop :=
  ∀ i j, i ≠ j → B (D i) (D j) =
    (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0)

omit hn in
/-- Off the diagonal each incidence in either direction contributes one. -/
theorem hasCyclePairings_iff : B.HasCyclePairings D ↔
    ∀ i j, i ≠ j → B (D i) (D j) =
      (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0) := Iff.rfl

private theorem contract_pairings {D : ZMod (n + 1) → M} (h : HasCyclePairings B D)
    (k : ZMod (n + 1)) (hk : B (D k) (D k) = -1) :
    HasCyclePairings B (fun i : ZMod n ↦ B.projectOffNegOne (D k) (D (skip k i))) := by
  intro i j hij
  rw [B.projectOffNegOne_pairing _ _ hk, h _ _ ((skip_injective k).ne hij),
    h _ _ (skip_ne k i), h _ _ (skip_ne k j).symm,
    ← skip_incidence k i j, ← skip_incidence k j i]
  have hi := (skip_injective k).ne hij
  have h₁ : (if k = skip k i + 1 then (1 : ℤ) else 0) *
      (if k = skip k j + 1 then 1 else 0) = 0 := by
    split_ifs <;> grind
  have h₂ : (if skip k i = k + 1 then (1 : ℤ) else 0) *
      (if skip k j = k + 1 then 1 else 0) = 0 := by
    split_ifs <;> grind
  rw [add_mul, mul_add, mul_add, h₁, h₂]
  ring

variable (h : HasCyclePairings B D)

include h in
/-- Each row of the Gram matrix records the two neighbors and the diagonal
contribution. In a singleton the two incidences are already in the diagonal. -/
theorem HasCyclePairings.pairing_sum_nsmul (w : ZMod n → ℕ) (k : ZMod n) :
    B (D k) (∑ i, w i • D i) =
      (w k : ℤ) * (B (D k) (D k) - (if k = k + 1 then 2 else 0)) +
      w (k - 1) + w (k + 1) := by
  have hh (i : ZMod n) : B (D k) (D i) =
      (if i = k then B (D k) (D k) - (if k = k + 1 then 2 else 0) else 0) +
      (if i = k - 1 then 1 else 0) + (if i = k + 1 then 1 else 0) := by
    by_cases hi : k = i
    · rw [← hi]
      have hs : k = k - 1 ↔ k = k + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
      simp only [hs, ite_true]
      split <;> ring
    have he : i = k - 1 ↔ k = i + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
    simp only [h k i hi, ite_eq_right (Ne.symm hi), zero_add, he, add_comm]
  rw [BilinForm.sum_right]
  simp only [map_nsmul, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
    congrArg (fun z : ℤ ↦ (w i : ℤ) * z) (hh i)]
  simp only [mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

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
  rw [h.pairing_sum_nsmul, ite_eq_right hne, sub_zero] at hrow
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
  rw [hs, mul_neg_one] at hrow
  exact ⟨k, hmax, hlt, hs, by omega⟩

private theorem sum_skip {D : ZMod (n + 1) → M} {w : ZMod (n + 1) → ℕ}
    (h : HasCyclePairings B D) (hnull : ∀ i, B (D i) (∑ j, w j • D j) = 0)
    (k : ZMod (n + 1)) (hk : B (D k) (D k) = -1) :
    ∑ i : ZMod n, w (skip k i) • B.projectOffNegOne (D k) (D (skip k i)) =
      ∑ i, w i • D i := by
  let P := B.projectOffNegOne (D k)
  have he : B (∑ j, w j • D j) (D k) = 0 := by
    rw [← hnull k, BilinForm.sum_left, BilinForm.sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · simp [hi]
    rw [map_nsmul, LinearMap.smul_apply, map_nsmul, h i k hi, h k i (Ne.symm hi), add_comm]
  have hP : P (∑ i, w i • D i) = ∑ i, w i • D i := by
    dsimp only [P]
    rw [BilinForm.projectOffNegOne_apply, he, zero_smul, add_zero]
  have hsum : ∑ i : ZMod n, w (skip k i) • D (skip k i) =
      ∑ j ∈ Finset.univ.erase k, w j • D j := by
    refine Finset.sum_bij (fun i _ ↦ skip k i)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨skip_ne k i, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ skip_injective k h) ?_ (fun _ _ ↦ rfl)
    intro j hj
    have hm : j ∈ Set.range (skip k) := by
      rw [range_skip]
      exact (Finset.mem_erase.mp hj).1
    obtain ⟨i, rfl⟩ := hm
    exact ⟨i, Finset.mem_univ _, rfl⟩
  have hh := Finset.sum_erase_add Finset.univ (fun j ↦ w j • D j) (Finset.mem_univ k)
  rw [← hsum] at hh
  have hc : P (D k) = 0 := by simp [P, hk]
  have hm := congrArg P hh
  rw [hP, map_add, map_nsmul, hc, smul_zero, add_zero, map_sum] at hm
  simpa only [map_nsmul] using hm

private theorem gram_of_sum (h : HasCyclePairings B D)
    (hnull : ∀ i, B (D i) (∑ j, D j) = 0) (i j : ZMod n) :
    B (D i) (D j) = (-2 : ℤ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0) := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one]
    have hr := h.pairing_sum_nsmul (fun _ ↦ 1) i
    simp only [one_smul, hnull, Nat.cast_one, one_mul] at hr
    split_ifs at hr ⊢ <;> omega
  · rw [h i j hij, ite_eq_right hij, mul_zero, zero_add]

include h hn in
/-- Contract all classes with coefficient greater than one, each at the moment it
has square `-1`. The uncontracted labels index a reduced cycle of the same
total class. The formula for its Gram matrix also covers a singleton. -/
theorem HasCyclePairings.exists_contraction_to_reduced
    (hw : ∀ i, 0 < w i) (hnull : ∀ i, B (D i) (∑ j, w j • D j) = 0)
    (hprim : Finset.univ.gcd w = 1) :
    ∃ (l : List (ZMod n)) (m : ℕ) (_ : NeZero m) (e : ZMod m ↪ ZMod n),
      l.Nodup ∧ (∀ i, i ∈ l ↔ 1 < w i) ∧ Set.range e = {i | w i = 1} ∧
      (∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1) ∧
      let F := fun j ↦ B.projectOffNegOnes (l.map D) (D (e j))
      ∑ i, w i • D i = ∑ j, F j ∧
      ∀ i j, B (F i) (F j) = (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0) := by
  revert hn
  induction n with
  | zero => intro hn; exact (NeZero.ne 0 rfl).elim
  | succ n ih =>
    intro _ hnull hprim
    by_cases hc : ∀ i j, w i = w j
    · have h₁ (i) : w i = 1 := by
        apply Nat.eq_one_of_dvd_one
        rw [← hprim]
        exact Finset.dvd_gcd fun j _ ↦ (hc i j).symm ▸ dvd_refl _
      refine ⟨[], _, inferInstance, Function.Embedding.refl _, List.nodup_nil,
        by simp [h₁], by ext; simp [h₁, Set.mem_range], by simp, ?_⟩
      simp only [List.map_nil, BilinForm.projectOffNegOnes_nil, LinearMap.id_apply,
        Function.Embedding.refl_apply]
      simp only [h₁, one_smul] at hnull ⊢
      exact ⟨trivial, gram_of_sum h hnull⟩
    obtain ⟨k, _, hlt, hk, hsum⟩ := h.exists_maximal_neg_one hw hnull hc
    have hne : n ≠ 0 := by
      rintro rfl
      exact hc fun i j ↦ congrArg w (@Subsingleton.elim _ (ZMod.subsingleton_iff.mpr rfl) i j)
    let : NeZero n := ⟨hne⟩
    let f : ZMod n ↪ ZMod (n + 1) := ⟨skip k, skip_injective k⟩
    let C : ZMod n → M := fun i ↦ B.projectOffNegOne (D k) (D (f i))
    have he : ∑ i, (w ∘ f) i • C i = ∑ i, w i • D i := sum_skip h hnull k hk
    have hn' (i) : B (C i) (∑ j, (w ∘ f) j • C j) = 0 := by
      rw [he]
      simp only [C, BilinForm.projectOffNegOne_apply, BilinForm.add_left, BilinForm.smul_left,
        hnull, mul_zero, add_zero]
    have hrange (i) : i ∈ Set.range f ↔ i ≠ k := by
      change i ∈ Set.range (skip k) ↔ _
      rw [range_skip]
      exact Iff.rfl
    have hg : Finset.univ.gcd (w ∘ f) = 1 := by
      apply Nat.eq_one_of_dvd_one
      refine dvd_trans ?_ (dvd_of_eq hprim)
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
    obtain ⟨l, m, hm, e, hl, hmem, hr, hsq, hδ, hgram⟩ :=
      ih (contract_pairings h k hk) (fun i ↦ hw (f i)) hn' hg
    have hf (i) : f i = skip k i := rfl
    have hfk (i) : f i ≠ k := skip_ne k i
    have hk' : 1 < w k := by have := hw (k + 1); omega
    refine ⟨k :: l.map f, m, hm, e.trans f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hl.map f.injective, hfk]
    · intro i
      by_cases hi : i = k
      · simp [hi, hk']
      have hm := (hrange i).mpr hi
      obtain ⟨j, rfl⟩ := hm
      simp [hfk, f.injective.eq_iff, hmem]
    · ext i
      simp only [Set.mem_range, Function.Embedding.trans_apply, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩
        exact show e j ∈ {i | (w ∘ f) i = 1} from hr ▸ Set.mem_range_self _
      · intro hi
        have hm := (hrange i).mpr fun hij ↦ hk'.ne (hi.symm.trans (congrArg w hij))
        obtain ⟨j, rfl⟩ := hm
        have hj : j ∈ Set.range e := by rw [hr]; exact hi
        obtain ⟨a, rfl⟩ := hj
        exact ⟨a, rfl⟩
    · simp only [List.map_cons, List.map_map, BilinForm.orthogonalizeNegOnes_cons, List.mem_cons,
        forall_eq_or_imp]
      exact ⟨hk, hsq⟩
    · rw [← he]
      simpa only [C, hf, List.map_cons, List.map_map, BilinForm.projectOffNegOnes_cons,
        LinearMap.comp_apply, Function.comp_def, Function.Embedding.trans_apply] using hδ
    · simpa only [C, hf, List.map_cons, List.map_map, BilinForm.projectOffNegOnes_cons,
        LinearMap.comp_apply, Function.comp_def, Function.Embedding.trans_apply] using hgram

end LinearMap.BilinForm
