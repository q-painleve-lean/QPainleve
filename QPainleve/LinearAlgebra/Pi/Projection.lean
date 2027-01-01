/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.Pi.RestrictProj
import QPainleve.Data.Set.Pair
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Pi.Blocks

/-! # Projections onto selected factors of a dependent product -/

public noncomputable section

namespace LinearMap

variable (R : Type*) [Semiring R] {ι κ : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)]

open TauCeti (restrictProj)

/-- A coordinate projection acts by the identity or zero in each factor. -/
theorem restrictProj_eq_piMap (s : ι → Prop) [DecidablePred s] :
    restrictProj (M := M) R s =
      piMap fun i ↦ if s i then LinearMap.id else 0 := by
  ext x i
  by_cases hi : s i <;> simp [piMap, hi]

/-- If the label at one coordinate occurs there alone, projection
to that label keeps precisely that coordinate. -/
theorem restrictProj_eq_single_comp_proj [DecidableEq ι] {s : ι → κ}
    (j : ι) (hj : ∀ i, s i = s j → i = j) [DecidablePred fun i ↦ s i ∈ ({s j} : Set κ)] :
    restrictProj (M := M) R (fun i ↦ s i ∈ ({s j} : Set κ)) = single R M j ∘ₗ proj j := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [show s i ≠ s j from fun e ↦ h (hj i e), h]

variable {s : ι → Prop} {i : ι}

@[simp] theorem restrictProj_false [h : DecidablePred fun _ : ι ↦ False] :
    @restrictProj R _ ι M _ _ (fun _ ↦ False) h = 0 := by
  ext x i
  simp

@[simp] theorem restrictProj_true [h : DecidablePred fun _ : ι ↦ True] :
    @restrictProj R _ ι M _ _ (fun _ ↦ True) h = LinearMap.id := by
  ext x i
  simp

/-- Complementary coordinate projections sum to the identity. -/
@[simp] theorem restrictProj_add_compl (s : ι → Prop) [DecidablePred s]
    [DecidablePred fun i ↦ ¬s i] :
    restrictProj (M := M) R s +
      restrictProj (M := M) R (fun i ↦ ¬s i) = LinearMap.id := by
  ext x i
  by_cases hi : s i <;> simp [hi]

/-- Composing two coordinate projections keeps their intersection. -/
@[simp] theorem restrictProj_comp (s t : ι → Prop) [DecidablePred s] [DecidablePred t]
    [DecidablePred fun i ↦ s i ∧ t i] :
    restrictProj (M := M) R s ∘ₗ
      restrictProj (M := M) R t =
        restrictProj (M := M) R (fun i ↦ s i ∧ t i) := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases hs : s i <;> by_cases ht : t i <;> simp [hs, ht]

/-- The selected coordinates are characterized by vanishing off the set. -/
theorem range_restrictProj (s : ι → Prop) [DecidablePred s] :
    range (restrictProj (M := M) R s) =
      ⨅ i, ⨅ _ : ¬s i, ker (proj i : (∀ i, M i) →ₗ[R] M i) := by
  rw [restrictProj_eq_piMap, range_piMap]
  ext x
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Submodule.mem_iInf, mem_ker,
    proj_apply]
  apply forall_congr' fun i ↦ ?_
  by_cases hi : s i <;> simp [hi]

/-- For a finite set the range is the sum of the selected summands. -/
theorem range_restrictProj_eq_iSup [DecidableEq ι] [DecidablePred s]
    (hs : {i | s i}.Finite) :
    range (restrictProj (M := M) R s) = ⨆ i, ⨆ _ : s i, range (single R M i) := by
  rw [range_restrictProj]
  exact (iSup_range_single_eq_iInf_ker_proj R M isCompl_compl hs).symm

variable {R M} [DecidableEq ι] [DecidablePred s]

@[simp] theorem restrictProj_single_of_mem (hi : s i) (x : M i) :
    restrictProj (M := M) R s (Pi.single i x) =
      Pi.single i x := by
  change (restrictProj (M := M) R s ∘ₗ single R M i) x = _
  rw [restrictProj_eq_piMap, piMap_comp_single, ite_eq_left hi]
  rfl

@[simp] theorem restrictProj_single_of_notMem (hi : ¬s i) (x : M i) :
    restrictProj (M := M) R s (Pi.single i x) = 0 := by
  change (restrictProj (M := M) R s ∘ₗ single R M i) x = _
  rw [restrictProj_eq_piMap, piMap_comp_single, ite_eq_right hi]
  simp

variable {N : κ → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]

/-- A map on a finite product respects a pair of projectors exactly
when every block crossing the two partitions is zero. -/
theorem comp_restrictProj_eq_iff [Finite ι] (f : (∀ i, M i) →ₗ[R] (∀ j, N j))
    (s : ι → Prop) (t : κ → Prop) [DecidablePred s] [DecidablePred t] :
    f ∘ₗ restrictProj (M := M) R s =
      restrictProj (M := N) R t ∘ₗ f ↔
      ∀ i j, ¬ (s i ↔ t j) → proj j ∘ₗ f ∘ₗ single R M i = 0 := by
  let := Fintype.ofFinite ι
  rw [← ofBlocks_proj_comp_comp_single f, restrictProj_eq_piMap, restrictProj_eq_piMap,
    ofBlocks_comp_piMap,
    piMap_comp_ofBlocks, ofBlocks_injective.eq_iff, funext_iff]
  apply forall_congr' fun i ↦ ?_
  rw [funext_iff]
  apply forall_congr' fun j ↦ ?_
  by_cases hi : s i <;> by_cases hj : t j <;> simp [hi, hj, eq_comm]

end LinearMap

namespace LinearEquiv

open LinearMap in
open TauCeti (restrictProj) in
/-- Transporting a projection to selected factors gives a projection
onto the corresponding summand in the ambient module. -/
theorem isProj_conj_restrictProj {K ι V : Type*} [CommSemiring K] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)] [AddCommMonoid V] [Module K V]
    (e : (∀ i, M i) ≃ₗ[K] V)
    (p : ι → Prop) [DecidablePred p] :
    IsProj (range (e.conj (restrictProj (M := M) K p)))
      (e.conj (restrictProj (M := M) K p)) := by
  apply (isProj_range_iff_isIdempotentElem _).mpr
  change (e.conj _).comp (e.conj _) = _
  rw [← conj_comp, restrictProj_comp]
  simp only [and_self]

variable (R : Type*) [Semiring R] {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {a b : ι} (hab : a ≠ b)
    (ht : ∀ i, i ≠ a → i ≠ b → Subsingleton (M i))

/-- Restriction to selected coordinates when every omitted factor is subsingleton. -/
def piRestrictSetOfSubsingleton {s : Set ι} (hs : ∀ i ∉ s, Subsingleton (M i)) :
    (∀ i, M i) ≃ₗ[R] (∀ i : s, M i) :=
  (piCongrLeft R M (Equiv.Set.univ ι)).symm ≪≫ₗ
    piRestrictOfSubsingleton R M (Set.subset_univ s) fun i _ hi ↦ hs i hi

@[simp] theorem piRestrictSetOfSubsingleton_apply {s : Set ι}
    (hs : ∀ i ∉ s, Subsingleton (M i)) (x : ∀ i, M i) (i : s) :
    piRestrictSetOfSubsingleton R M hs x i = x i := by
  erw [piRestrictSetOfSubsingleton, trans_apply, piRestrictOfSubsingleton_apply,
    piCongrLeft_symm_apply]
  rfl

@[simp] theorem piRestrictSetOfSubsingleton_symm_apply {s : Set ι}
    (hs : ∀ i ∉ s, Subsingleton (M i)) [DecidablePred (· ∈ s)]
    (x : ∀ i : s, M i) (i : ι) :
    (piRestrictSetOfSubsingleton R M hs).symm x i = if hi : i ∈ s then x ⟨i, hi⟩ else 0 := by
  by_cases hi : i ∈ s
  · rw [dite_eq_left hi]
    simpa only [piRestrictSetOfSubsingleton_apply] using
      congrFun ((piRestrictSetOfSubsingleton R M hs).apply_symm_apply x) ⟨i, hi⟩
  · exact (hs i hi).elim _ _

/-- Projection to two distinct coordinates is an equivalence if every omitted
factor is subsingleton. -/
def piPairOfSubsingleton (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → Subsingleton (M i)) :
    (∀ i, M i) ≃ₗ[R] M a × M b :=
  piRestrictSetOfSubsingleton R M (s := {a, b})
      (fun i hi ↦ ht i (fun h ↦ hi (by simp [h])) (fun h ↦ hi (by simp [h]))) ≪≫ₗ
    (piCongrLeft R (fun i : ({a, b} : Set ι) ↦ M i) (Set.pairIndex hab)).symm ≪≫ₗ
      piFinTwo R _ ≪≫ₗ
        LinearEquiv.prodCongr (LinearEquiv.cast (R := R) (M := M) (Set.pairIndex_zero hab))
          (LinearEquiv.cast (R := R) (M := M) (Set.pairIndex_one hab))

@[simp] theorem piPairOfSubsingleton_apply (x : ∀ i, M i) :
    piPairOfSubsingleton R M hab ht x = (x a, x b) := by
  have hc : ∀ {i j : ι} (h : i = j), LinearEquiv.cast (R := R) (M := M) h (x i) = x j := by
    rintro i _ rfl
    rfl
  erw [piPairOfSubsingleton, trans_apply, trans_apply, trans_apply, prodCongr_apply, piFinTwo_apply]
  simp only [piCongrLeft_symm_apply, piRestrictSetOfSubsingleton_apply]
  exact Prod.ext (hc (Set.pairIndex_zero hab)) (hc (Set.pairIndex_one hab))

@[simp] theorem piPairOfSubsingleton_symm_apply [DecidableEq ι] (y : M a × M b) :
    (piPairOfSubsingleton R M hab ht).symm y = Pi.single a y.1 + Pi.single b y.2 := by
  apply (piPairOfSubsingleton R M hab ht).symm_apply_eq.mpr
  simp [hab, Ne.symm hab]

end LinearEquiv
