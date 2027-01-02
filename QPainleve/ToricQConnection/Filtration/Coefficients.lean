/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.BaseChange
public import QPainleve.Algebra.Module.Filtration.Simultaneous.BaseChange
public import QPainleve.Algebra.Module.Filtration.Coefficient.Basic
import all QPainleve.Algebra.Module.Filtration.Intersection.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-! # Simultaneous coefficients of a positive filtration interval -/

public noncomputable section

open Module TensorProduct Submodule Submodule.IntersectionStep

namespace QPainleve.ToricQConnection.Filtration

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d l r : ι → ℤ} {e : ℤ}
  (hf : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
  (hd : 0 ≤ d) (hr : r ⬝ᵥ d < e)

variable {C : ι → Module.End R M} {c : ι → ℤ → R} (hl : l ≤ r)
  (hc : ∀ i, ∀ n < r i, ∀ x ∈ F i n, C i x - c i n • x ∈ F i (n + 1))
  (hs : ∀ i, ∀ s ∈ Set.Ico (l i) (r i), ∀ n < s, IsUnit (c i s - c i n))

local notation "splitAt" => fun i ↦
  Module.End.filtrationIntervalEquiv (ha i) (hex i) (hc i) (hs i)
local notation "lifts" => hf.hasGradeLifts ha hd hr hex (l := l)

/-- The simultaneous coefficient map is an isomorphism whenever the upper
intersection has positive expected rank. -/
def coefficientEquiv :
    (intersectionStep F l).Subquotient (intersectionStep F r) ≃ₗ[R]
      ∀ i, ∀ s : Set.Ico (l i) (r i), (F i s).Subquotient (F i (s + 1)) :=
  Subquotient.intervalEquiv ha hl lifts splitAt

@[simp] theorem coefficientEquiv_mk (x : intersectionStep F l) (i : ι)
    (s : Set.Ico (l i) (r i)) :
    coefficientEquiv hf ha hex hd hr hl hc hs (Submodule.Quotient.mk x) i s =
      Module.End.filtrationCoeff (ha i) (hex i)
        (fun n hn ↦ hc i n (hn.trans_lt s.property.2)) (hs i s s.property) x.val := by
  erw [coefficientEquiv, Subquotient.intervalEquiv_mk, Module.End.filtrationIntervalEquiv_mk]

variable (S : Type*) [Ring S] [Algebra R S]

/-- After any scalar extension the same coefficients split the interval.
No flatness is needed. -/
def coefficientEquivBaseChange (S : Type*) [Ring S] [Algebra R S] :
    S ⊗[R] (intersectionStep F l).Subquotient (intersectionStep F r) ≃ₗ[S]
      ∀ i, ∀ s : Set.Ico (l i) (r i), S ⊗[R] (F i s).Subquotient (F i (s + 1)) :=
  Subquotient.intervalEquivBaseChange ha hl lifts splitAt S

/-- On a pure tensor, each coefficient is the scalar extension of the corresponding
coefficient of the original quotient class. -/
@[simp] theorem coefficientEquivBaseChange_tmul (a : S)
    (q : (intersectionStep F l).Subquotient (intersectionStep F r)) (i : ι)
    (s : Set.Ico (l i) (r i)) :
    coefficientEquivBaseChange hf ha hex hd hr hl hc hs S (a ⊗ₜ[R] q) i s =
      a ⊗ₜ[R] coefficientEquiv hf ha hex hd hr hl hc hs q i s :=
  Subquotient.intervalEquivBaseChange_tmul ha hl lifts splitAt S a q i s

open scoped Submodule.Subquotient

/-- Recompute the coefficient equivalence over any base algebra. The expected
fiber hypotheses ensure that positive intersections commute with scalar extension
and the visible grade numerators remain embedded. -/
def coefficientEquivRecomputed :
    (intersectionStep (fun i n ↦ (F i n).baseChange S) l).Subquotient
        (intersectionStep (fun i n ↦ (F i n).baseChange S) r) ≃ₗ[S]
      ∀ i, ∀ s : Set.Ico (l i) (r i),
        ((F i s).baseChange S).Subquotient ((F i (s + 1)).baseChange S) :=
  Subquotient.intervalEquivRecomputed ha hl lifts splitAt S
    (fun i _ h ↦ hf.injective_lTensor_step_of_le ha hex hd hr S i h.2.le)
    (hf.baseChange_intersectionStep ha hex hd hr S)

/-- On the class of a pure tensor in the recomputed window, coefficient extraction
agrees with scalar extension and the canonical base change of the grade. -/
@[simp] theorem coefficientEquivRecomputed_mk_tmul (a : S) (x : intersectionStep F l)
    (i : ι) (s : Set.Ico (l i) (r i)) :
    coefficientEquivRecomputed hf ha hex hd hr hl hc hs S
      (Submodule.Quotient.mk
        (⟨a ⊗ₜ[R] x.val, (mem_intersectionStep _).mpr fun j ↦
          baseChange_mono S (intersectionStep_le F j) (tmul_mem_baseChange_of_mem a x.property)⟩ :
          intersectionStep (fun i n ↦ (F i n).baseChange S) l)) i s =
      baseChangeSubquotientEquiv (hf.injective_lTensor_step_of_le ha hex hd hr S i s.property.2.le)
        (Or.inl (ha i (by omega : (s : ℤ) ≤ s + 1)))
        (coefficientEquivBaseChange hf ha hex hd hr hl hc hs S
          (a ⊗ₜ[R] Submodule.Quotient.mk x) i s) :=
  Subquotient.intervalEquivRecomputed_mk_tmul ha hl lifts splitAt S
    (fun i _ h ↦ hf.injective_lTensor_step_of_le ha hex hd hr S i h.2.le)
    (hf.baseChange_intersectionStep ha hex hd hr S) a x i s

omit hr hc in
/-- The natural map from a higher pair of bounds to a lower one
retains the common coefficients and inserts zeros below the source interval. -/
theorem coefficientEquiv_map {l' r' : ι → ℤ}
    (hl' : l' ≤ r') (hr' : r' ⬝ᵥ d < e) (hl₀ : l ≤ l') (hr₀ : r ≤ r')
    (hc' : ∀ i, ∀ n < r' i, ∀ x ∈ F i n, C i x - c i n • x ∈ F i (n + 1))
    (hs' : ∀ i, ∀ s ∈ Set.Ico (l' i) (r' i), ∀ n < s, IsUnit (c i s - c i n))
    (x : (intersectionStep F l').Subquotient (intersectionStep F r')) (i : ι)
    (s : Set.Ico (l i) (r i)) :
    coefficientEquiv hf ha hex hd
      (lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hr₀ hd) hr') hl
      (fun j n hn ↦ hc' j n (hn.trans_le (hr₀ j))) hs
      (Subquotient.map LinearMap.id
        (show intersectionStep F l' ≤ (intersectionStep F l).comap LinearMap.id from
          antitone_intersectionStep F ha hl₀)
        (show intersectionStep F r' ≤ (intersectionStep F r).comap LinearMap.id from
          antitone_intersectionStep F ha hr₀) x) i s =
      if h : l' i ≤ s.val then
        coefficientEquiv hf ha hex hd hr' hl' hc' hs' x i
          ⟨s.val, h, s.property.2.trans_le (hr₀ i)⟩
      else 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Subquotient.map_mk]
  erw [coefficientEquiv, Subquotient.intervalEquiv_mk]
  have h := Module.End.filtrationIntervalEquiv_map (ha i) (hex i) (hs i) (hl₀ i) (hr₀ i)
    (hc' i) (hs' i) (Submodule.Quotient.mk
      (⟨y.val, (mem_intersectionStep F).mp y.property i⟩ : F i (l' i))) s
  rw [Subquotient.map_mk] at h
  split
  next hi =>
    erw [coefficientEquiv, Subquotient.intervalEquiv_mk]
    simpa only [dite_eq_left hi] using h
  next hi => simpa only [dite_eq_right hi] using h

omit hr hc in
/-- Scalar extension of the bound-change map retains the shared coefficients
and inserts zeros below the source interval, on arbitrary tensors. -/
theorem coefficientEquivBaseChange_map {l' r' : ι → ℤ}
    (hl' : l' ≤ r') (hr' : r' ⬝ᵥ d < e) (hl₀ : l ≤ l') (hr₀ : r ≤ r')
    (hc' : ∀ i, ∀ n < r' i, ∀ x ∈ F i n, C i x - c i n • x ∈ F i (n + 1))
    (hs' : ∀ i, ∀ s ∈ Set.Ico (l' i) (r' i), ∀ n < s, IsUnit (c i s - c i n))
    (x : S ⊗[R] (intersectionStep F l').Subquotient (intersectionStep F r')) (i : ι)
    (s : Set.Ico (l i) (r i)) :
    coefficientEquivBaseChange hf ha hex hd
      (lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hr₀ hd) hr') hl
      (fun j n hn ↦ hc' j n (hn.trans_le (hr₀ j))) hs S
      ((Subquotient.map LinearMap.id
        (show intersectionStep F l' ≤ (intersectionStep F l).comap LinearMap.id from
          antitone_intersectionStep F ha hl₀)
        (show intersectionStep F r' ≤ (intersectionStep F r).comap LinearMap.id from
          antitone_intersectionStep F ha hr₀)).baseChange S x) i s =
      if h : l' i ≤ s.val then
        coefficientEquivBaseChange hf ha hex hd hr' hl' hc' hs' S x i
          ⟨s.val, h, s.property.2.trans_le (hr₀ i)⟩
      else 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a q =>
    rw [LinearMap.baseChange_tmul, coefficientEquivBaseChange_tmul,
      coefficientEquiv_map hf ha hex hd hl hs hl' hr' hl₀ hr₀ hc' hs']
    split <;> simp
  | add y z hy hz =>
    simp only [map_add, Pi.add_apply, hy, hz]
    split <;> simp

local notation "FS" => fun i n ↦ Submodule.baseChange S (F i n)
local notation "haS" => fun i {_ _} h ↦ baseChange_mono S (ha i h)

omit hr hc in
/-- Recomputing both windows after scalar extension gives the same rule for
the map from the higher bounds, even over a nonflat coefficient algebra. -/
theorem coefficientEquivRecomputed_map {l' r' : ι → ℤ}
    (hl' : l' ≤ r') (hr' : r' ⬝ᵥ d < e) (hl₀ : l ≤ l') (hr₀ : r ≤ r')
    (hc' : ∀ i, ∀ n < r' i, ∀ x ∈ F i n, C i x - c i n • x ∈ F i (n + 1))
    (hs' : ∀ i, ∀ s ∈ Set.Ico (l' i) (r' i), ∀ n < s, IsUnit (c i s - c i n))
    (x : (intersectionStep FS l').Subquotient (intersectionStep FS r')) (i : ι)
    (s : Set.Ico (l i) (r i)) :
    coefficientEquivRecomputed hf ha hex hd
      (lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hr₀ hd) hr') hl
      (fun j n hn ↦ hc' j n (hn.trans_le (hr₀ j))) hs S
      (Subquotient.map LinearMap.id
        (show intersectionStep FS l' ≤ (intersectionStep FS l).comap LinearMap.id from
          antitone_intersectionStep FS haS hl₀)
        (show intersectionStep FS r' ≤ (intersectionStep FS r).comap LinearMap.id from
          antitone_intersectionStep FS haS hr₀) x) i s =
      if h : l' i ≤ s.val then
        coefficientEquivRecomputed hf ha hex hd hr' hl' hc' hs' S x i
          ⟨s.val, h, s.property.2.trans_le (hr₀ i)⟩
      else 0 := by
  have hp := lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hl' hd) hr'
  let e := (baseChangeSubquotientEquiv
    (hf.injective_lTensor_intersectionStep ha hex hd hp S)
    (Or.inl (antitone_intersectionStep F ha hl'))).trans
      (subquotientEquivOfEq _ _ _ _ (hf.baseChange_intersectionStep ha hex hd hr' S)
        (hf.baseChange_intersectionStep ha hex hd hp S))
  obtain ⟨z, rfl⟩ := e.surjective x
  induction z using TensorProduct.inductionOn with
  | tmul a q =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [e, LinearEquiv.trans_apply, baseChangeSubquotientEquiv_tmul_mk,
      subquotientEquivOfEq_mk, Subquotient.map_mk, LinearMap.id_apply]
    have h := coefficientEquivBaseChange_map hf ha hex hd hl hs S hl' hr' hl₀ hr₀ hc' hs'
      (a ⊗ₜ[R] Submodule.Quotient.mk y) i s
    rw [LinearMap.baseChange_tmul, Subquotient.map_mk] at h
    erw [coefficientEquivRecomputed_mk_tmul _ _ _ _ _ _ _ _ S a
      (⟨y.val, antitone_intersectionStep F ha hl₀ y.property⟩ : intersectionStep F l), h]
    split
    · erw [coefficientEquivRecomputed_mk_tmul _ _ _ _ _ _ _ _ S a y]
    · exact map_zero _
  | add y z hy hz =>
    simp only [map_add, Pi.add_apply, hy, hz]
    split <;> simp

end QPainleve.ToricQConnection.Filtration
