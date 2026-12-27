/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.NullWeights

/-!
# Order independence for contractions of square −1

A complete elimination order contracts a vector of square −1 at each step and
ends when there are none left. Under positive null weights and even incidences
any candidate for the first step stays unchanged until it is contracted.
One can therefore move it to the front of any complete order by swapping
orthogonal steps. Induction gives equality up to permutation and identical
projections of the whole module. Consequently `completeNegOneContraction`
depends only on the form and family. Any complete order computes its two
outputs by `IsCompleteNegOneOrder.completeNegOneContraction_eq`.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section General

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {D : ι → M} {l : List ι}

/-- A complete order eliminates only vectors of square −1, with the square
computed at the moment of elimination, and stops when none remain. -/
@[mk_iff]
structure IsCompleteNegOneOrder (B : BilinForm R M) (D : ι → M) (l : List ι) : Prop where
  /-- All the listed steps are legal. -/
  legal : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1
  /-- There are no further legal steps. Eliminated vectors already map to zero. -/
  terminal : ∀ i, let x := B.projectOffNegOnes (l.map D) (D i)
                  B x x ≠ -1

/-- A contraction is complete when none of the projected classes has square −1. -/
def NegOneContraction.IsComplete (C : B.NegOneContraction D) : Prop :=
  ∀ i, B (C.projection (D i)) (C.projection (D i)) ≠ -1

theorem NegOneContraction.isComplete_iff (C : B.NegOneContraction D) :
    C.IsComplete ↔ ∀ i, B (C.projection (D i)) (C.projection (D i)) ≠ -1 := Iff.rfl

/-- Over a nontrivial ring it suffices to test the surviving boundary classes. -/
theorem NegOneContraction.isComplete_iff_forall_boundary [Nontrivial R]
    (C : B.NegOneContraction D) :
    C.IsComplete ↔ ∀ i, B (C.boundary i).val (C.boundary i).val ≠ -1 := by
  simp only [isComplete_iff, coe_boundary]
  refine ⟨fun h i ↦ h i.val, fun h i ↦ ?_⟩
  by_cases hi : i ∈ C.eliminated
  · simp [hi]
  · exact h ⟨i, hi⟩

/-- Completeness of a legal computation is exactly completeness of its result. -/
@[simp]
theorem NegOneContraction.isComplete_ofOrder_iff
    (hl : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1) :
    (NegOneContraction.ofOrder hl).IsComplete ↔ B.IsCompleteNegOneOrder D l := by
  rw [isComplete_iff, ofOrder_projection]
  exact ⟨fun h ↦ ⟨hl, h⟩, fun h ↦ h.terminal⟩

private theorem nodup_and_zero_notMem_of_orthogonalizeNegOnes [Nontrivial R]
    (t : List M) (h : ∀ c ∈ B.orthogonalizeNegOnes t, B c c = -1) :
    t.Nodup ∧ (0 : M) ∉ t := by
  cases t with
  | nil => simp
  | cons c t =>
    simp only [orthogonalizeNegOnes_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨hl, hz⟩ := nodup_and_zero_notMem_of_orthogonalizeNegOnes _ h.2
    rw [List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨fun hc ↦ hz ?_, hl.of_map _⟩, fun hc ↦ ?_, fun h₀ ↦ hz ?_⟩
    · simpa [h.1] using List.mem_map_of_mem (f := B.projectOffNegOne c) hc
    · simpa [← hc] using h.1
    · simpa using List.mem_map_of_mem (f := B.projectOffNegOne c) h₀
termination_by t.length

/-- A legal list cannot revisit a label, since after its first occurrence
the corresponding vector is zero for all subsequent steps. -/
theorem nodup_of_orthogonalizeNegOnes [Nontrivial R]
    (h : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1) : l.Nodup :=
  (nodup_and_zero_notMem_of_orthogonalizeNegOnes _ h).1.of_map _

/-- The empty order is complete precisely when no initial square is −1. -/
@[simp]
theorem isCompleteNegOneOrder_nil_iff :
    B.IsCompleteNegOneOrder D [] ↔ ∀ i, B (D i) (D i) ≠ -1 := by
  simp [isCompleteNegOneOrder_iff]

/-- After checking the first square, update the whole family and check the tail. -/
@[simp]
theorem isCompleteNegOneOrder_cons_iff {k : ι} :
    B.IsCompleteNegOneOrder D (k :: l) ↔
      B (D k) (D k) = -1 ∧ B.IsCompleteNegOneOrder (B.projectOffNegOne (D k) ∘ D) l := by
  simp only [isCompleteNegOneOrder_iff, List.map_cons, orthogonalizeNegOnes_cons,
    projectOffNegOnes_cons, List.map_map, List.mem_cons, forall_eq_or_imp, LinearMap.comp_apply,
    Function.comp_apply, and_assoc]

/-- Every finite family admits a complete order. Each step strictly decreases
the number of nonzero labels, even when some vectors coincide. -/
theorem exists_completeNegOneOrder [Finite ι] [Nontrivial R] (B : BilinForm R M) (D : ι → M) :
    ∃ l, B.IsCompleteNegOneOrder D l := by
  classical
  let := Fintype.ofFinite ι
  suffices hh : ∀ S : Finset ι, (∀ i, i ∉ S → D i = 0) →
      ∃ l, B.IsCompleteNegOneOrder D l from
    hh Finset.univ (by simp)
  intro S
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    intro hD
    by_cases h : ∃ k, B (D k) (D k) = -1
    · obtain ⟨k, hk⟩ := h
      have hkS : k ∈ S := by
        by_contra hn
        simp [hD k hn] at hk
      obtain ⟨l, hl⟩ := ih (S.erase k) (Finset.erase_ssubset hkS)
        (B.projectOffNegOne (D k) ∘ D) (by
          intro i hi
          by_cases hik : i = k
          · simp [hik, hk]
          have he : i ∉ S := fun hiS ↦ hi (Finset.mem_erase.mpr ⟨hik, hiS⟩)
          simp [hD i he])
      exact ⟨k :: l, isCompleteNegOneOrder_cons_iff.mpr ⟨hk, hl⟩⟩
    exact ⟨[], isCompleteNegOneOrder_nil_iff.mpr (not_exists.mp h)⟩

/-- Two consecutive orthogonal eliminations can be performed in the opposite order. -/
theorem IsCompleteNegOneOrder.swap (hB : B.IsRefl) {i j : ι}
    (h : B.IsCompleteNegOneOrder D (i :: j :: l)) (hij : B (D i) (D j) = 0) :
    B.IsCompleteNegOneOrder D (j :: i :: l) := by
  have hji := hB.eq_iff.mp hij
  have hp : B.projectOffNegOne (D j) (D i) = D i := by simp [hij]
  have hq : B.projectOffNegOne (D i) (D j) = D j := by simp [hji]
  have he : B.projectOffNegOne (D i) ∘ (B.projectOffNegOne (D j) ∘ D) =
      B.projectOffNegOne (D j) ∘ (B.projectOffNegOne (D i) ∘ D) := by
    funext k
    simp only [Function.comp_apply]
    rw [projectOffNegOne_apply _ (D j) (D k), map_add, map_smul, hq,
      projectOffNegOne_apply _ (D i) (D k), map_add, map_smul, hp,
      projectOffNegOne_apply _ (D j) (D k), add_right_comm]
  rw [isCompleteNegOneOrder_cons_iff, isCompleteNegOneOrder_cons_iff, Function.comp_apply, hq] at h
  rw [isCompleteNegOneOrder_cons_iff, isCompleteNegOneOrder_cons_iff, Function.comp_apply, hp, he]
  exact ⟨h.2.1, h.1, h.2.2⟩

end General

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] {B : BilinForm ℤ M}
  {D : ι → M} {w : ι → ℤ}

/-- A label of minimum weight survives every legal sequence, including all
initial segments. This applies in particular to every label of weight one. -/
theorem notMem_of_min_weight_of_square_neg_one (hB : B.IsSymm)
    (hw : B.HasPositiveNullWeights D w) {i : ι} (hi : ∀ j, w i ≤ w j)
    {l : List ι} (hl : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1) :
    i ∉ l := by
  induction l generalizing D with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, orthogonalizeNegOnes_cons, List.map_map,
      List.mem_cons, forall_eq_or_imp] at hl
    have hne : i ≠ k := by
      intro he
      obtain ⟨j, hj⟩ := hw.exists_weight_lt_of_square_neg_one hl.1
      exact hj.not_ge (he ▸ hi j)
    rw [List.mem_cons, not_or]
    exact ⟨hne, ih (hw.projectOffNegOne hB hl.1) hl.2⟩

/-- All labels of minimum weight survive a contraction, even a partial one. -/
theorem NegOneContraction.notMem_eliminated_of_min_weight (C : B.NegOneContraction D)
    (hB : B.IsSymm) (hw : B.HasPositiveNullWeights D w) {i : ι} (hi : ∀ j, w i ≤ w j) :
    i ∉ C.eliminated := by
  obtain ⟨l, hl, he, _⟩ := C.exists_order
  rw [he]
  exact notMem_of_min_weight_of_square_neg_one hB hw hi hl

/-- Any initially eligible label can be moved to the front of a complete order.
Only disjoint contractions precede its original position. -/
theorem IsCompleteNegOneOrder.exists_perm_cons (hB : B.IsSymm)
    (hw : B.HasPositiveNullWeights D w) {k : ι} (hk : B (D k) (D k) = -1)
    {l : List ι} (hl : B.IsCompleteNegOneOrder D l) :
    ∃ t, l.Perm (k :: t) ∧ B.IsCompleteNegOneOrder D (k :: t) := by
  induction l generalizing D with
  | nil => exact False.elim (isCompleteNegOneOrder_nil_iff.mp hl k hk)
  | cons i l ih =>
    by_cases hki : i = k
    · subst i
      exact ⟨l, .refl _, hl⟩
    obtain ⟨hi, hl⟩ := isCompleteNegOneOrder_cons_iff.mp hl
    have hij := hw.pairing_eq_zero_of_square_neg_one hB.isRefl hi hk hki
    have hk' : (B.projectOffNegOne (D i) ∘ D) k = D k := by
      have hki' := hB.isRefl.eq_iff.mp hij
      simp [hki']
    obtain ⟨t, ht, hc⟩ := ih (hw.projectOffNegOne hB hi) (by rwa [hk']) hl
    exact ⟨i :: t, (ht.cons i).trans (.swap _ _ _),
      (isCompleteNegOneOrder_cons_iff.mpr ⟨hi, hc⟩).swap hB.isRefl hij⟩

/-- All complete contraction orders delete the same labels. Each label occurs at most once. -/
theorem IsCompleteNegOneOrder.perm (hB : B.IsSymm) (hw : B.HasPositiveNullWeights D w)
    {l t : List ι} (hl : B.IsCompleteNegOneOrder D l) (ht : B.IsCompleteNegOneOrder D t) :
    l.Perm t := by
  induction l generalizing D t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons i t =>
      exact False.elim (isCompleteNegOneOrder_nil_iff.mp hl i
        (isCompleteNegOneOrder_cons_iff.mp ht).1)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := isCompleteNegOneOrder_cons_iff.mp hl
    obtain ⟨t', ht', he⟩ := ht.exists_perm_cons hB hw hi
    have hu := ih (hw.projectOffNegOne hB hi) hl (isCompleteNegOneOrder_cons_iff.mp he).2
    exact (hu.cons i).trans ht'.symm

/-- Complete elimination is independent of every choice as a linear map on the
ambient module, including on classes away from the boundary. -/
theorem IsCompleteNegOneOrder.projectOffNegOnes_eq (hB : B.IsSymm)
    (hw : B.HasPositiveNullWeights D w) {l t : List ι}
    (hl : B.IsCompleteNegOneOrder D l) (ht : B.IsCompleteNegOneOrder D t) :
    B.projectOffNegOnes (l.map D) = B.projectOffNegOnes (t.map D) := by
  apply B.projectOffNegOnes_eq_of_span_eq hB.isRefl hl.legal ht.legal
  congr 1
  ext c
  exact ((hl.perm hB hw ht).map D).mem_iff

/-- The eliminated set and the ambient projection are jointly unique. No
normalization or choice of positive null weighting is needed. -/
theorem existsUnique_completeNegOneContraction (hB : B.IsSymm)
    (hw : ∃ w, B.HasPositiveNullWeights D w) :
    ∃! C : B.NegOneContraction D, C.IsComplete := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨l, hl⟩ := B.exists_completeNegOneOrder D
  refine ⟨NegOneContraction.ofOrder hl.legal,
    (NegOneContraction.isComplete_ofOrder_iff _).mpr hl, fun C hC ↦ ?_⟩
  obtain ⟨t, ht, he, hp⟩ := C.exists_order
  have ht' : B.IsCompleteNegOneOrder D t :=
    ⟨ht, by rw [← hp]; exact hC⟩
  apply NegOneContraction.ext
  · rw [he, NegOneContraction.ofOrder_eliminated]
    exact Set.ext fun _ ↦ (ht'.perm hB hw hl).mem_iff
  · rw [hp, NegOneContraction.ofOrder_projection]
    exact ht'.projectOffNegOnes_eq hB hw hl

variable (B D) (hB : B.IsSymm) (hw : ∃ w, B.HasPositiveNullWeights D w)

/-- The unique complete lattice contraction. Its remaining module is the range
of its projection, and `NegOneContraction.boundary` gives the surviving classes. -/
noncomputable def completeNegOneContraction : B.NegOneContraction D :=
  (existsUnique_completeNegOneContraction hB hw).exists.choose

@[simp]
theorem isComplete_completeNegOneContraction :
    (B.completeNegOneContraction D hB hw).IsComplete :=
  (existsUnique_completeNegOneContraction hB hw).exists.choose_spec

variable {B D}

/-- Identify the canonical result without choosing an order. -/
theorem NegOneContraction.isComplete_iff_eq (C : B.NegOneContraction D) :
    C.IsComplete ↔ C = B.completeNegOneContraction D hB hw :=
  ⟨fun h ↦ (existsUnique_completeNegOneContraction hB hw).unique h
    (B.isComplete_completeNegOneContraction D hB hw), by rintro rfl; simp⟩

/-- Any complete order computes the canonical eliminated set and projection together. -/
theorem IsCompleteNegOneOrder.completeNegOneContraction_eq {l : List ι}
    (hl : B.IsCompleteNegOneOrder D l) :
    B.completeNegOneContraction D hB hw = NegOneContraction.ofOrder hl.legal :=
  ((NegOneContraction.isComplete_iff_eq hB hw _).mp
    ((NegOneContraction.isComplete_ofOrder_iff _).mpr hl)).symm

end LinearMap.BilinForm
