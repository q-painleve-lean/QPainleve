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
projections of the whole module.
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

/-- After checking the first square, update the whole family and check the tail. -/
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
    exact ⟨[], by simp [isCompleteNegOneOrder_iff, not_exists.mp h]⟩

/-- Equality of the eliminated spans suffices for equality of the resulting
linear projections, regardless of how the vectors are listed. -/
theorem projectOffNegOnes_eq_of_span_eq (hB : B.IsRefl) {l t : List M}
    (hl : ∀ c ∈ B.orthogonalizeNegOnes l, B c c = -1)
    (ht : ∀ c ∈ B.orthogonalizeNegOnes t, B c c = -1)
    (he : Submodule.span R {c | c ∈ l} = Submodule.span R {c | c ∈ t}) :
    B.projectOffNegOnes l = B.projectOffNegOnes t := by
  rw [B.projectOffNegOnes_eq_projection hB l hl, B.projectOffNegOnes_eq_projection hB t ht]
  simp only [he]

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

/-- Any initially eligible label can be moved to the front of a complete order.
Only disjoint contractions precede its original position. -/
theorem IsCompleteNegOneOrder.exists_perm_cons (hB : B.IsSymm)
    (hw : B.HasPositiveNullWeights D w) {k : ι} (hk : B (D k) (D k) = -1)
    {l : List ι} (hl : B.IsCompleteNegOneOrder D l) :
    ∃ t, l.Perm (k :: t) ∧ B.IsCompleteNegOneOrder D (k :: t) := by
  induction l generalizing D with
  | nil => exact False.elim (hl.terminal k (by simpa using hk))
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

/-- All complete contraction orders delete the same labels with the same multiplicities. -/
theorem IsCompleteNegOneOrder.perm (hB : B.IsSymm) (hw : B.HasPositiveNullWeights D w)
    {l t : List ι} (hl : B.IsCompleteNegOneOrder D l) (ht : B.IsCompleteNegOneOrder D t) :
    l.Perm t := by
  induction l generalizing D t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons i t =>
      exact False.elim (hl.terminal i (by simpa using (isCompleteNegOneOrder_cons_iff.mp ht).1))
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
  apply projectOffNegOnes_eq_of_span_eq hB.isRefl hl.legal ht.legal
  congr 1
  ext c
  exact ((hl.perm hB hw ht).map D).mem_iff

end LinearMap.BilinForm
