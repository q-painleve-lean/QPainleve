/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic

import QPainleve.Data.Fin.Finset

/-!
# Selection of successive positive-section pivots

The degree estimate for positive-section preparation uses the sum of the orders selected
on the original resolving tower. A pivot removes the earliest stage of maximal order.
The other section stages keep their order when the tower is reindexed, and the reverse
center is off the new positive section. The remaining selection therefore still consists
of the largest orders, and subtracting their sum from the current fiber coefficient gives
the same integer throughout preparation.
-/

public section

namespace QPainleve

variable {ι κ α : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder α]

/-- A selection of up to `steps` stages from the candidate stages `s`.
Larger base orders take priority, with earlier stages taking priority in a tie. -/
structure IsPositiveSectionSelection (s : Finset ι) (order : ι → α) (steps : ℕ)
    (selected : Finset ι) : Prop where
  /-- The selected stages belong to the section. -/
  subset : selected ⊆ s
  /-- The selection fills all the available slots up to the number of section stages. -/
  card_eq : selected.card = min steps s.card
  /-- An earlier stage of at least the same order has priority over a selected stage. -/
  mem_of_lt_of_le : ∀ i ∈ selected, ∀ j ∈ s, j < i → order i ≤ order j → j ∈ selected
  /-- All unselected stages have order bounded by each selected order. -/
  order_le : ∀ i ∈ selected, ∀ j ∈ s, j ∉ selected → order j ≤ order i

/-- The first `steps` candidates in decreasing order, breaking ties by increasing stage.
The caller supplies the candidate set, so positivity is a separate geometric condition. -/
def positiveSectionSelection (s : Finset ι) (order : ι → α) (steps : ℕ) : Finset ι :=
  let key (i : ι) := toLex (OrderDual.toDual (order i), i)
  let r (i j : ι) := key i ≤ key j
  let : DecidableRel r := fun i j ↦ inferInstanceAs (Decidable (key i ≤ key j))
  let : IsTrans ι r := ⟨fun _ _ _ ↦ le_trans⟩
  let : Std.Total r := ⟨fun i j ↦ le_total (key i) (key j)⟩
  let : Std.Antisymm r := ⟨fun _ _ hij hji ↦
    congrArg (fun x ↦ (ofLex x).2) (le_antisymm hij hji)⟩
  ((s.sort r).take steps).toFinset

/-- Sorting by the two priorities fills exactly the requested number of available slots. -/
theorem isPositiveSectionSelection (s : Finset ι) (order : ι → α) (steps : ℕ) :
    IsPositiveSectionSelection s order steps (positiveSectionSelection s order steps) := by
  unfold positiveSectionSelection
  extract_lets key r _ _ _ _
  let ordered := s.sort r
  let top := (ordered.take steps).toFinset
  have hsorted : ordered.Pairwise r := s.pairwise_sort r
  have horder (i) (hi : i ∈ top) (j) (hj : j ∈ s) (hj' : j ∉ top) :
      order j ≤ order i ∧ (order i = order j → i ≤ j) := by
    have hm : j ∈ ordered.take steps ++ ordered.drop steps := by
      rw [List.take_append_drop]
      exact (Finset.mem_sort r).mpr hj
    have htail := (List.mem_append.mp hm).resolve_left (mt List.mem_toFinset.mpr hj')
    exact Prod.Lex.toLex_le_toLex'.mp
      (hsorted.rel_of_mem_take_of_mem_drop (List.mem_toFinset.mp hi) htail)
  refine ⟨fun _ hi ↦ (Finset.mem_sort r).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)),
    ?_, ?_, fun i hi j hj hj' ↦ (horder i hi j hj hj').1⟩
  · exact (List.toFinset_card_of_nodup ((s.sort_nodup r).sublist
      (List.take_sublist steps ordered))).trans (by rw [List.length_take, Finset.length_sort])
  · intro i hi j hj hji hle
    by_contra hj'
    obtain ⟨h, ht⟩ := horder i hi j hj hj'
    exact hji.not_ge (ht (le_antisymm hle h))

namespace IsPositiveSectionSelection

variable {s selected : Finset ι} {order : ι → α} {steps : ℕ}

/-- The two priorities and the cardinality determine the selected set uniquely. -/
theorem iff_eq :
    IsPositiveSectionSelection s order steps selected ↔
      selected = positiveSectionSelection s order steps := by
  have h := isPositiveSectionSelection s order steps
  refine ⟨fun g ↦ ?_, fun he ↦ he.symm ▸ h⟩
  have hc := g.card_eq.trans h.card_eq.symm
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp fun hs ↦
    hne (Finset.eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp fun hs ↦
    hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
  rcases lt_or_ge i j with hij | hij
  · exact hi' (h.mem_of_lt_of_le j hj i (g.subset hi) hij (g.order_le i hi j (h.subset hj) hj'))
  · have hji := lt_of_le_of_ne hij (fun he ↦ hj' (he.symm ▸ hi))
    exact hj' (g.mem_of_lt_of_le i hi j (h.subset hj) hji (h.order_le j hj i (g.subset hi) hi'))

/-- A lower cutoff restricts only the number of slots. The selected stages still
have priority among all candidates, including those below the cutoff. -/
theorem of_filter_lt {c : α}
    (h : IsPositiveSectionSelection (s.filter fun i ↦ c < order i) order steps selected) :
    IsPositiveSectionSelection s order
      (min steps (s.filter fun i ↦ c < order i).card) selected where
  subset := h.subset.trans (Finset.filter_subset ..)
  card_eq :=
    h.card_eq.trans (min_eq_left ((min_le_right ..).trans (Finset.card_filter_le ..))).symm
  mem_of_lt_of_le i hi j hj hji hle :=
    h.mem_of_lt_of_le i hi j (Finset.mem_filter.mpr
      ⟨hj, ((Finset.mem_filter.mp (h.subset hi)).2).trans_le hle⟩) hji hle
  order_le i hi j hj hj' := by
    by_cases hpos : c < order j
    · exact h.order_le i hi j (Finset.mem_filter.mpr ⟨hj, hpos⟩) hj'
    · exact (le_of_not_gt hpos).trans (Finset.mem_filter.mp (h.subset hi)).2.le

/-- The earliest stage of maximal order belongs to every selection with a positive slot count. -/
theorem mem_of_earliest_max (h : IsPositiveSectionSelection s order steps selected)
    (hsteps : 0 < steps) {p : ι} (hp : p ∈ s) (hmax : ∀ i ∈ s, order i ≤ order p)
    (hearly : ∀ i ∈ s, i < p → order i < order p) : p ∈ selected := by
  by_contra hmissing
  have hcard : 0 < selected.card := by
    rw [h.card_eq]
    exact lt_min hsteps (Finset.card_pos.mpr ⟨p, hp⟩)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  have heq := le_antisymm (hmax i (h.subset hi)) (h.order_le i hi p hp hmissing)
  have hpi : p < i := lt_of_le_of_ne (le_of_not_gt fun hlt ↦
    (hearly i (h.subset hi) hlt).ne heq) (fun hpi ↦ hmissing (hpi ▸ hi))
  exact hmissing (h.mem_of_lt_of_le i hi p hp hpi heq.le)

/-- Removing one selected stage leaves a selection for one fewer step. -/
theorem erase (h : IsPositiveSectionSelection s order (steps + 1) selected)
    {p : ι} (hp : p ∈ selected) :
    IsPositiveSectionSelection (s.erase p) order steps (selected.erase p) where
  subset := Finset.erase_subset_erase _ h.subset
  card_eq := by
    rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem (h.subset hp), h.card_eq]
    omega
  mem_of_lt_of_le := by
    intro i hi j hj hji hle
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_erase.mpr ⟨hne, h.mem_of_lt_of_le i (Finset.mem_of_mem_erase hi) j hjs hji hle⟩
  order_le := by
    intro i hi j hj hj'
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    exact h.order_le i (Finset.mem_of_mem_erase hi) j hjs
      (fun hmem ↦ hj' (Finset.mem_erase.mpr ⟨hne, hmem⟩))

end IsPositiveSectionSelection

variable {order : ι → α} {steps : ℕ}

@[simp]
theorem positiveSectionSelection_zero (s : Finset ι) (order : ι → α) :
    positiveSectionSelection s order 0 = ∅ :=
  Finset.card_eq_zero.mp (by simpa using (isPositiveSectionSelection s order 0).card_eq)

@[simp]
theorem positiveSectionSelection_empty (order : ι → α) (steps : ℕ) :
    positiveSectionSelection ∅ order steps = ∅ :=
  Finset.subset_empty.mp (isPositiveSectionSelection ∅ order steps).subset

/-- Selection commutes with increasing reindexings preserving the orders on the candidates. -/
theorem positiveSectionSelection_map (e : κ ↪o ι) (t : Finset κ) (order' : κ → α)
    (horder : ∀ i ∈ t, order (e i) = order' i) :
    positiveSectionSelection (t.map e.toEmbedding) order steps =
      (positiveSectionSelection t order' steps).map e.toEmbedding := by
  symm
  apply IsPositiveSectionSelection.iff_eq.mp
  have h := isPositiveSectionSelection t order' steps
  refine ⟨Finset.map_subset_map.mpr h.subset, ?_, ?_, ?_⟩
  · simpa only [Finset.card_map] using h.card_eq
  · intro i hi j hj hji hle
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
    refine Finset.mem_map_of_mem _ (h.mem_of_lt_of_le i₀ hi₀ j₀ hj₀ (e.lt_iff_lt.mp hji) ?_)
    simpa only [RelEmbedding.coe_toEmbedding, horder i₀ (h.subset hi₀), horder j₀ hj₀] using hle
  · intro i hi j hj hj'
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
    simpa only [RelEmbedding.coe_toEmbedding, horder i₀ (h.subset hi₀), horder j₀ hj₀] using
      h.order_le i₀ hi₀ j₀ hj₀ (fun hjmem ↦ hj' (Finset.mem_map_of_mem _ hjmem))

/-- The fiber coefficient after subtracting the orders of the selected pivots.
Both the candidates and their orders are read on the original tower. -/
def preparedFiberCoefficient (s : Finset ι) (order : ι → ℤ) (steps : ℕ) (a : ℤ) : ℤ :=
  a - ∑ i ∈ positiveSectionSelection s order steps, order i

theorem preparedFiberCoefficient_def (s : Finset ι) (order : ι → ℤ) (steps : ℕ) (a : ℤ) :
    preparedFiberCoefficient s order steps a =
      a - ∑ i ∈ positiveSectionSelection s order steps, order i := (rfl)

@[simp]
theorem preparedFiberCoefficient_zero (s : Finset ι) (order : ι → ℤ) (a : ℤ) :
    preparedFiberCoefficient s order 0 a = a := by
  simp [preparedFiberCoefficient]

/-- Transport the selection through a pivot at the earliest maximal stage `p` when the
reverse center is off the positive section and the remaining stages retain their orders.
If the new fiber coefficient is `a - order p`, subtracting the remaining selected orders
gives the same final coefficient as subtracting all originally selected orders from `a`. -/
theorem positiveSectionSelection_pivot {n : ℕ} {s : Finset (Fin (n + 1))}
    {order : Fin (n + 1) → ℤ} {s' : Finset (Fin (1 + n))}
    {order' : Fin (1 + n) → ℤ} (k : ℕ)
    {p : Fin (n + 1)} (hp : p ∈ s)
    (hmax : ∀ i ∈ s, order i ≤ order p)
    (hearly : ∀ i ∈ s, i < p → order i < order p)
    (hhead : Fin.castAdd n (0 : Fin 1) ∉ s')
    (hstages : ∀ i : Fin n, i.natAdd 1 ∈ s' ↔ p.succAbove i ∈ s)
    (horder : ∀ i : Fin n, p.succAbove i ∈ s → order' (i.natAdd 1) = order (p.succAbove i)) :
    let selected := positiveSectionSelection s order (k + 1)
    let selected' := positiveSectionSelection s' order' k
    s'.card = s.card - 1 ∧
      (∀ i : Fin n, i.natAdd 1 ∈ selected' ↔ p.succAbove i ∈ selected) ∧
      ∀ a : ℤ, preparedFiberCoefficient s' order' k (a - order p) =
        preparedFiberCoefficient s order (k + 1) a := by
  let retained := Finset.univ.filter (fun i : Fin n ↦ p.succAbove i ∈ s)
  have hs : s.erase p = retained.map (Fin.succAboveOrderEmb p).toEmbedding := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_map, Fin.succAboveOrderEmb_toEmbedding,
      Fin.succAboveEmb_apply, retained, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hi⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hne
      exact ⟨j, hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Fin.succAbove_ne p j, hj⟩
  have hs' : s' = retained.map (Fin.natAddOrderEmb 1).toEmbedding :=
    s'.eq_map_natAddEmb_of_mem (fun l ↦ p.succAbove l ∈ s)
      (fun j ↦ Subsingleton.elim j 0 ▸ hhead) hstages
  let selected := positiveSectionSelection s order (k + 1)
  have h := isPositiveSectionSelection s order (k + 1)
  have hmem := h.mem_of_earliest_max (Nat.succ_pos k) hp hmax hearly
  let indices := positiveSectionSelection retained (order ∘ p.succAbove) k
  have hindices : selected.erase p = indices.map (Fin.succAboveOrderEmb p).toEmbedding := by
    rw [IsPositiveSectionSelection.iff_eq.mp (h.erase hmem), hs]
    exact positiveSectionSelection_map _ _ _ (fun _ _ ↦ rfl)
  have htarget : positiveSectionSelection s' order' k =
      indices.map (Fin.natAddOrderEmb 1).toEmbedding := by
    rw [hs']
    exact positiveSectionSelection_map _ _ _ (fun i hi ↦ horder i (Finset.mem_filter.mp hi).2)
  dsimp only [preparedFiberCoefficient]
  rw [htarget]
  refine ⟨?_, ?_, fun a ↦ ?_⟩
  · rw [hs', Finset.card_map, ← Finset.card_erase_of_mem hp, hs, Finset.card_map]
  · intro i
    simp only [Fin.natAddOrderEmb_toEmbedding, ← Fin.natAddEmb_apply, Finset.mem_map']
    have hi : p.succAbove i ∈ selected.erase p ↔ i ∈ indices := by
      rw [hindices, Fin.succAboveOrderEmb_toEmbedding, ← Fin.succAboveEmb_apply, Finset.mem_map']
    rw [Finset.mem_erase, and_iff_right (Fin.succAbove_ne p i)] at hi
    exact hi.symm
  · have hpivot := Finset.add_sum_erase selected order hmem
    rw [hindices, Finset.sum_map] at hpivot
    rw [Finset.sum_map, ← hpivot, sub_add_eq_sub_sub]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦
      horder i (Finset.mem_filter.mp ((isPositiveSectionSelection _ _ _).subset hi)).2

end QPainleve
