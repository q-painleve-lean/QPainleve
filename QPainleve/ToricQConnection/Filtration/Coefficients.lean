/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Interval
public import QPainleve.Algebra.Module.Filtration.Coefficient.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import all QPainleve.Algebra.Module.Filtration.Intersection

/-! # Simultaneous coefficients of a positive filtration interval -/

public noncomputable section

open Module TensorProduct Submodule Submodule.IntersectionStep

namespace QPainleve.ToricQConnection.Filtration

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d l r : ι → ℤ}
  (hf : HasExpectedFibers F d) (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
  (hd : 0 ≤ d) (hr : r ⬝ᵥ d < 1)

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

variable (S : Type*) [CommRing S] [Algebra R S]

/-- After any scalar extension the same coefficients split the interval.
No flatness is needed. -/
def coefficientEquivBaseChange (S : Type*) [CommRing S] [Algebra R S] :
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

/-- Fix the quotient module structure for the dependent product of recomputed grades. -/
local instance recomputedGradeModule (P Q : Submodule R M) :
    Module S ((P.baseChange S).Subquotient (Q.baseChange S)) :=
  Submodule.Quotient.module _

variable (hp : Function.Injective ((intersectionStep F l).subtype.lTensor S))
    (hg : ∀ i, ∀ n ∈ Set.Ico (l i) (r i), Function.Injective ((F i n).subtype.lTensor S))
    (hrc : (intersectionStep F r).baseChange S =
      intersectionStep (fun i n ↦ (F i n).baseChange S) r)

/-- Recompute both intersections and each grade in the extended module. The lower
intersection and the visible grade numerators must embed after tensoring with `S`.
Comparison at the upper endpoint implies comparison at the lower endpoint by
independent lifting. -/
def coefficientEquivRecomputed :
    (intersectionStep (fun i n ↦ (F i n).baseChange S) l).Subquotient
        (intersectionStep (fun i n ↦ (F i n).baseChange S) r) ≃ₗ[S]
      ∀ i, ∀ s : Set.Ico (l i) (r i),
        ((F i s).baseChange S).Subquotient ((F i (s + 1)).baseChange S) :=
  let hlc : (intersectionStep F l).baseChange S =
      intersectionStep (fun i n ↦ (F i n).baseChange S) l :=
    ((lifts).independentLifts ha hl).baseChange_iInf (antitone_intersectionStep F ha hl) hrc
  ((subquotientEquivOfEq _ _ _ _ hrc hlc).symm.trans
    (baseChangeSubquotientEquiv hp
      (Or.inl (antitone_intersectionStep F ha hl))).symm).trans <|
    (coefficientEquivBaseChange hf ha hex hd hr hl hc hs S).trans <|
      LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun s ↦
        baseChangeSubquotientEquiv (hg i s s.property)
          (Or.inl (ha i (by omega : (s : ℤ) ≤ s + 1)))

/-- On the class of a pure tensor in the recomputed window, coefficient extraction
agrees with scalar extension and the canonical base change of the grade. -/
@[simp] theorem coefficientEquivRecomputed_mk_tmul (a : S) (x : intersectionStep F l)
    (i : ι) (s : Set.Ico (l i) (r i)) :
    coefficientEquivRecomputed hf ha hex hd hr hl hc hs S hp hg hrc
      (Submodule.Quotient.mk
        (⟨a ⊗ₜ[R] x.val, (mem_intersectionStep _).mpr fun j ↦
          baseChange_mono S (intersectionStep_le F j) (tmul_mem_baseChange_of_mem a x.property)⟩ :
          intersectionStep (fun i n ↦ (F i n).baseChange S) l)) i s =
      baseChangeSubquotientEquiv (hg i s s.property)
        (Or.inl (ha i (by omega : (s : ℤ) ≤ s + 1)))
        (coefficientEquivBaseChange hf ha hex hd hr hl hc hs S
          (a ⊗ₜ[R] Submodule.Quotient.mk x) i s) := by
  simp only [coefficientEquivRecomputed, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  erw [subquotientEquivOfEq_symm_mk, ← baseChangeSubquotientEquiv_tmul_mk hp
    (Or.inl (antitone_intersectionStep F ha hl)) a x, LinearEquiv.symm_apply_apply]

/-- The natural map from a higher pair of bounds to a lower one
retains the common coefficients and inserts zeros below the source interval. -/
theorem coefficientEquiv_map {l' r' : ι → ℤ}
    (hl' : l' ≤ r') (hr' : r' ⬝ᵥ d < 1) (hl₀ : l ≤ l') (hr₀ : r ≤ r')
    (hc' : ∀ i, ∀ n < r' i, ∀ x ∈ F i n, C i x - c i n • x ∈ F i (n + 1))
    (hs' : ∀ i, ∀ s ∈ Set.Ico (l' i) (r' i), ∀ n < s, IsUnit (c i s - c i n))
    (x : (intersectionStep F l').Subquotient (intersectionStep F r')) (i : ι)
    (s : Set.Ico (l i) (r i)) :
    coefficientEquiv hf ha hex hd hr hl hc hs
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
  rw [Subquotient.map_mk, coefficientEquiv_mk]
  split
  · rw [coefficientEquiv_mk]
    rfl
  · have hy := (mem_intersectionStep F).mp y.property i
    exact (Module.End.filtrationCoeff_eq_zero_iff (ha i) (hex i)
      (fun n hn ↦ hc i n (hn.trans_lt s.property.2)) (hs i s s.property)
      (ha i (by omega : s.val ≤ l' i) hy)).mpr (ha i (by omega) hy)

end QPainleve.ToricQConnection.Filtration
