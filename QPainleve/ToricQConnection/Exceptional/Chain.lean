/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.RoundTrip
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.Exact

/-!
# Exceptional contributions from a chain with vanishing endpoints

The labels in a boundary chain are in reverse blowup order. A forward arrow
goes from vertex `i + 1` to vertex `i`, so its index is the coefficient of
the corresponding total exceptional class in the point part. Equivalently,
the Euler characteristic of its cofiber has the opposite sign.

For any scalar, the generalized dimension is unchanged across edges bearing
a different label. Between two successive occurrences of the same label
the common dimension counts copies of the difference of the exceptional
classes, with the later blowup entering positively.
-/

public section

open LinearMap Module

namespace QPainleve.ToricQConnection

variable {K : Type*} {n : ℕ} (t : Fin n → K)

/-- Two occurrences of the same label with no intervening occurrence.
The smaller index is the later blowup. -/
def ConsecutiveCenters (i j : Fin n) : Prop :=
  i < j ∧ t i = t j ∧ ∀ k, i < k → k < j → t k ≠ t j

@[grind =] theorem consecutiveCenters_iff {i j : Fin n} :
    ConsecutiveCenters t i j ↔ i < j ∧ t i = t j ∧ ∀ k, i < k → k < j → t k ≠ t j := by rfl

section Ring

variable [CommRing K] (V : Fin (n + 1) → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Linear data at the vertices of a boundary chain. The two factorizations
at each edge imply that both arrows intertwine the vertex operators. -/
@[ext] structure BoundaryChain where
  /-- Tangential coordinate at each vertex. -/
  coordinate : ∀ j, End K (V j)
  /-- Arrow toward the base vertex. -/
  forward : ∀ i : Fin n, V i.succ →ₗ[K] V i.castSucc
  /-- Opposite arrow. -/
  backward : ∀ i : Fin n, V i.castSucc →ₗ[K] V i.succ
  /-- Round trip starting at the vertex farther from the base. -/
  source : ∀ i, backward i ∘ₗ forward i = coordinate i.succ - t i • 1
  /-- Round trip starting at the vertex closer to the base. -/
  target : ∀ i, forward i ∘ₗ backward i = coordinate i.castSucc - t i • 1

namespace BoundaryChain

variable {t V} (D : BoundaryChain t V)

/-- The forward arrow intertwines the vertex coordinates. -/
theorem coordinate_comp_forward (i : Fin n) :
    D.coordinate i.castSucc ∘ₗ D.forward i = D.forward i ∘ₗ D.coordinate i.succ :=
  (D.forward i).comp_eq_of_roundTrips (D.backward i) (D.source i) (D.target i)

/-- The backward arrow intertwines the vertex coordinates. -/
theorem coordinate_comp_backward (i : Fin n) :
    D.coordinate i.succ ∘ₗ D.backward i = D.backward i ∘ₗ D.coordinate i.castSucc :=
  (D.backward i).comp_eq_of_roundTrips (D.forward i) (D.target i) (D.source i)

/-- Finite kernels suffice to propagate finiteness outward from the base. -/
theorem finite_vertex [IsNoetherianRing K] [Module.Finite K (V 0)]
    (hk : ∀ i, Module.Finite K (ker (D.forward i))) (j : Fin (n + 1)) :
    Module.Finite K (V j) := by
  induction j using Fin.induction with
  | zero => infer_instance
  | succ i ih =>
    have := hk i
    exact Module.Finite.of_exact (D.forward i).exact_subtype_rangeRestrict
      (D.forward i).surjective_rangeRestrict

end BoundaryChain

end Ring

namespace BoundaryChain

section

variable [Field K] {t} {V : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (D : BoundaryChain t V)

/-- With the base zero, the exceptional coordinates detect a nonzero vertex. -/
theorem forall_index_eq_zero_iff [Subsingleton (V 0)]
    (hk : ∀ i, Module.Finite K (ker (D.forward i))) :
    (∀ i, (D.forward i).index = 0) ↔ ∀ j, Subsingleton (V j) := by
  have : ∀ j, Module.Finite K (V j) := D.finite_vertex hk
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => infer_instance
    | succ i ih =>
      have he := h i
      rw [index_eq_of_finiteDimensional, finrank_zero_of_subsingleton (M := V i.castSucc),
        Nat.cast_zero, sub_zero, Nat.cast_eq_zero, finrank_zero_iff] at he
      exact he
  · intro h i
    rw [index_eq_of_finiteDimensional, finrank_zero_of_subsingleton, finrank_zero_of_subsingleton,
      sub_self]

/-- Multiplicity of the edge label in the characteristic polynomial immediately
before the edge in the traversal from the base. -/
noncomputable def copies (i : Fin n) [Module.Finite K (V i.castSucc)] : ℕ :=
  (D.coordinate i.castSucc).charpoly.rootMultiplicity (t i)

/-- The multiplicity equals the dimension of the maximal generalized eigenspace. -/
theorem copies_eq_finrank_maxGenEigenspace (i : Fin n) [Module.Finite K (V i.castSucc)] :
    D.copies i = finrank K ((D.coordinate i.castSucc).maxGenEigenspace (t i)) := by
  rw [copies, finrank_maxGenEigenspace_eq]

variable {G : Type*} [AddCommGroup G] (E : Fin n → G)

/-- Value of the last matching edge before a vertex, with zero used when
the label has not appeared. -/
private noncomputable def previous (t : Fin n → K) (j : Fin (n + 1)) (a : K) : G := by
  classical
  exact Fin.induction (motive := fun _ ↦ G) 0 (fun i z ↦ if t i = a then E i else z) j

omit [Field K] in
private theorem previous_succ (i : Fin n) (a : K) [DecidableEq K] :
    previous E t i.succ a = if t i = a then E i else previous E t i.castSucc a := by
  unfold previous
  rw [Fin.induction_succ]
  split <;> simp_all

variable [∀ j, Module.Finite K (V j)]

private theorem previous_of_nonzero [Subsingleton (V 0)] (a : K) (j : Fin (n + 1))
    (h : finrank K ((D.coordinate j).maxGenEigenspace a) ≠ 0) :
    ∃ i : Fin n, i.castSucc < j ∧ t i = a ∧ previous E t j a = E i ∧
      ∀ k : Fin n, i < k → k.castSucc < j → t k ≠ a := by
  classical
  induction j using Fin.induction with
  | zero => exact (h finrank_zero_of_subsingleton).elim
  | succ i ih =>
    rw [previous_succ]
    split
    · next he =>
        exact ⟨i, Fin.castSucc_lt_succ, he, rfl, fun _ hik hk ↦
          (not_le.mpr hik (Fin.castSucc_lt_succ_iff.mp hk)).elim⟩
    · next he =>
        have hr := sub_finrank_maxGenEigenspace_of_roundTrips (D.forward i) (D.backward i)
          (D.source i) (D.target i) a
        simp [Ne.symm he] at hr
        obtain ⟨l, hl, ht, hv, hn⟩ := ih (by omega)
        refine ⟨l, hl.trans Fin.castSucc_lt_succ, ht, hv, fun k hk hk' ↦ ?_⟩
        by_cases e : k = i
        · exact e.symm ▸ he
        · exact hn k hk (Fin.castSucc_lt_castSucc_iff.mpr
            (lt_of_le_of_ne (Fin.castSucc_lt_succ_iff.mp hk') e))

private noncomputable def balance (j : Fin (n + 1)) : G := by
  classical
  exact ∑ a ∈ Finset.univ.image t,
    finrank K ((D.coordinate j).maxGenEigenspace a) • previous E t j a

private theorem balance_step (i : Fin n) :
    D.balance E i.succ - D.balance E i.castSucc =
      (D.forward i).index • E i + D.copies i • (E i - previous E t i.castSucc (t i)) := by
  classical
  unfold balance
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (t i)]
  · have hr := sub_finrank_maxGenEigenspace_of_roundTrips (D.forward i) (D.backward i)
      (D.source i) (D.target i) (t i)
    rw [ite_eq_left rfl] at hr
    rw [previous_succ, ite_eq_left rfl, ← hr, sub_smul, natCast_zsmul, natCast_zsmul,
      smul_sub, copies_eq_finrank_maxGenEigenspace]
    abel
  · intro a _ ha
    have hr := sub_finrank_maxGenEigenspace_of_roundTrips (D.forward i) (D.backward i)
      (D.source i) (D.target i) a
    rw [ite_eq_right ha, sub_eq_zero, Nat.cast_inj] at hr
    rw [previous_succ, ite_eq_right (Ne.symm ha), hr, sub_self]
  · exact fun hn ↦ (hn (Finset.mem_image_of_mem t (Finset.mem_univ i))).elim

/-- Decompose the exceptional part in any additive group of classes. Each
nonzero multiplicity occurs between successive equal centers. Here `p i`
is the index of the *later* blowup, which comes first in the arrow order. -/
theorem exists_consecutive_decomposition [Subsingleton (V 0)] [Subsingleton (V (Fin.last n))] :
    ∃ p : Fin n → Fin n, (∀ i, D.copies i ≠ 0 → ConsecutiveCenters t (p i) i) ∧
      ∑ i, (D.forward i).index • E i = ∑ i, D.copies i • (E (p i) - E i) := by
  have hex (i : Fin n) : ∃ l, D.copies i ≠ 0 →
      ConsecutiveCenters t l i ∧ previous E t i.castSucc (t i) = E l := by
    by_cases h : D.copies i = 0
    · exact ⟨i, fun hn ↦ (hn h).elim⟩
    rw [copies_eq_finrank_maxGenEigenspace] at h
    obtain ⟨l, hl, he, hp, hn⟩ := D.previous_of_nonzero E (t i) i.castSucc h
    exact ⟨l, fun _ ↦ ⟨⟨Fin.castSucc_lt_castSucc_iff.mp hl, he, fun k hk hk' ↦
      hn k hk (Fin.castSucc_lt_castSucc_iff.mpr hk')⟩, hp⟩⟩
  choose p hp using hex
  refine ⟨p, fun i h ↦ (hp i h).1, ?_⟩
  have htel := Fin.sum_univ_succ_sub_castSucc (D.balance E)
  have hz : D.balance E (Fin.last n) - D.balance E 0 = 0 := by
    simp [balance, finrank_zero_of_subsingleton]
  simp_rw [D.balance_step] at htel
  rw [Finset.sum_add_distrib, hz, ← eq_neg_iff_add_eq_zero] at htel
  rw [htel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : D.copies i = 0
  · simp [h]
  · rw [(hp i h).2, ← smul_neg, neg_sub]

/-- A nonzero chain with zero endpoints requires a repeated center. More
precisely, some consecutive pair carries a positive generalized dimension.
Thus distinct centers exclude all such nonzero chains. -/
theorem exists_consecutive_of_nontrivial [Subsingleton (V 0)] [Subsingleton (V (Fin.last n))]
    (j : Fin (n + 1)) [Nontrivial (V j)] :
    ∃ a b, ConsecutiveCenters t a b ∧ 0 < D.copies b := by
  have hi : ¬ ∀ i, (D.forward i).index = 0 := by
    rw [D.forall_index_eq_zero_iff (fun _ ↦ inferInstance)]
    exact fun h ↦ not_subsingleton (V j) (h j)
  obtain ⟨i, hi⟩ := not_forall.mp hi
  obtain ⟨p, hp, he⟩ :=
    D.exists_consecutive_decomposition (fun l ↦ if i = l then (1 : ℤ) else 0)
  have hex : ¬ ∀ b, D.copies b = 0 := by
    intro hz
    exact hi (by simpa [hz, smul_ite] using he)
  obtain ⟨b, hb⟩ := not_forall.mp hex
  exact ⟨p b, b, hp b hb, Nat.pos_of_ne_zero hb⟩

/-- If the class lost at each successive occurrence of a center is in an
additive submonoid, so is the negative of the total exceptional contribution. -/
theorem neg_sum_index_smul_mem [Subsingleton (V 0)] [Subsingleton (V (Fin.last n))]
    (P : AddSubmonoid G) (h : ∀ i j, ConsecutiveCenters t i j → E j - E i ∈ P) :
    -(∑ i, (D.forward i).index • E i) ∈ P := by
  obtain ⟨p, hp, he⟩ := D.exists_consecutive_decomposition E
  rw [he, ← Finset.sum_neg_distrib]
  apply P.sum_mem
  intro i _
  by_cases hi : D.copies i = 0
  · simpa only [hi, zero_smul, neg_zero] using P.zero_mem
  · rw [← smul_neg, neg_sub]
    exact P.nsmul_mem (h _ _ (hp i hi)) _

end

variable {ρ : Type*} [Field K] [Fintype ρ] {n : ρ → ℕ}
    {t : ∀ r, Fin (n r) → K} {V : ∀ r, Fin (n r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (A : ∀ r, BoundaryChain (t r) (V r))
    [∀ r, Subsingleton (V r 0)]
    (hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).forward j)))

include hk in
/-- In independent exceptional coordinates the total point part vanishes
exactly when every vertex vanishes. Only the base vertices need to be zero
for this detection result. -/
theorem sum_index_smul_eq_zero_iff {G : Type*} [AddCommGroup G]
    (E : (Σ r, Fin (n r)) → G) (hE : LinearIndependent ℤ E) :
    (∑ r, ∑ j, ((A r).forward j).index • E ⟨r, j⟩) = 0 ↔
      ∀ r j, Subsingleton (V r j) := by
  constructor
  · intro h r
    have hc := (Fintype.linearIndependent_iff.mp hE)
      (fun p ↦ ((A p.1).forward p.2).index) (by rwa [Fintype.sum_sigma])
    exact ((A r).forall_index_eq_zero_iff (hk r)).mp fun j ↦ hc ⟨r, j⟩
  · intro h
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [((A r).forall_index_eq_zero_iff (hk r)).mpr (h r) j, zero_smul]

end BoundaryChain

end QPainleve.ToricQConnection
