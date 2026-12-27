/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Simultaneous restriction to a family of subquotients

Restriction is always injective. For a finite family it is bijective precisely
when each coordinate admits representatives vanishing at all the other coordinates.
-/

public noncomputable section

namespace Submodule.Subquotient

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (P Q : ι → Submodule R M)

/-- Send a common representative to all its classes. -/
def simultaneous :
    (⨅ i, P i).Subquotient (⨅ i, Q i) →ₗ[R] ∀ i, (P i).Subquotient (Q i) :=
  LinearMap.pi fun i ↦ map LinearMap.id (iInf_le P i) (iInf_le Q i)

@[simp] theorem simultaneous_mk (x : ↥(⨅ i, P i)) (i : ι) :
    simultaneous P Q (Quotient.mk x) i =
      Quotient.mk (⟨x.val, (mem_iInf P).mp x.property i⟩ : P i) := by
  simp [simultaneous]

/-- Triviality in each coordinate forces triviality in the common quotient. -/
theorem simultaneous_injective : Function.Injective (simultaneous P Q) := by
  rw [injective_iff_map_eq_zero, (mkQ_surjective _).forall]
  simp [funext_iff, mem_iInf]

/-- Every class has a representative lying in all numerators and in every
denominator except possibly its own. -/
def IndependentLifts : Prop :=
  ∀ i, P i ≤ ((⨅ k, P k) ⊓ ⨅ j, ⨅ _ : j ≠ i, Q j) ⊔ Q i

theorem independentLifts_iff : IndependentLifts P Q ↔
    ∀ i, P i ≤ ((⨅ k, P k) ⊓ ⨅ j, ⨅ _ : j ≠ i, Q j) ⊔ Q i := by rfl

/-- A preimage of a tuple supported at one index gives an isolated lift. -/
theorem independentLifts_of_surjective (hs : Function.Surjective (simultaneous P Q)) :
    IndependentLifts P Q := by
  classical
  intro i x hx
  obtain ⟨y, hy⟩ := hs (Pi.single i (Quotient.mk (⟨x, hx⟩ : P i)))
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ y
  have he := congrFun hy i
  rw [simultaneous_mk, Pi.single_eq_same, eq_comm, mk_eq_mk_iff] at he
  refine mem_sup.mpr ⟨z.val, ⟨z.property, ?_⟩, x - z.val, he, by abel⟩
  refine (mem_iInf _).mpr fun j ↦ (mem_iInf _).mpr fun hji ↦ ?_
  have hj := congrFun hy j
  rw [simultaneous_mk, Pi.single_eq_of_ne hji, mk_eq_zero_iff] at hj
  exact hj

/-- For a finite family the common lift is the sum of isolated lifts. -/
theorem simultaneous_surjective_iff [Finite ι] :
    Function.Surjective (simultaneous P Q) ↔ IndependentLifts P Q := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨independentLifts_of_surjective P Q, fun h y ↦ ?_⟩
  have he (i : ι) : ∃ z, simultaneous P Q z = Pi.single i (y i) := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective _ (y i)
    obtain ⟨z, ⟨hz, hz'⟩, w, hw, hzw⟩ := mem_sup.mp (h i x.property)
    refine ⟨Quotient.mk (⟨z, hz⟩ : ↥(⨅ i, P i)), funext fun j ↦ ?_⟩
    rw [simultaneous_mk]
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same, ← hx, eq_comm, mk_eq_mk_iff]
      change x.val - z ∈ Q i
      rwa [← hzw, add_sub_cancel_left]
    · rw [Pi.single_eq_of_ne hj, mk_eq_zero_iff]
      exact (mem_iInf _).mp ((mem_iInf _).mp hz' j) hj
  choose z hz using he
  refine ⟨∑ i, z i, ?_⟩
  simpa only [map_sum, hz] using Finset.univ_sum_single y

/-- Simultaneous restriction as an isomorphism when the lifts exist. -/
def simultaneousEquiv [Finite ι] (h : IndependentLifts P Q) :
    (⨅ i, P i).Subquotient (⨅ i, Q i) ≃ₗ[R] ∀ i, (P i).Subquotient (Q i) :=
  LinearEquiv.ofBijective _ ⟨simultaneous_injective P Q, (simultaneous_surjective_iff P Q).mpr h⟩

@[simp] theorem simultaneousEquiv_apply [Finite ι] (h : IndependentLifts P Q) (x) :
    simultaneousEquiv P Q h x = simultaneous P Q x := by rfl

/-- Simultaneous restriction commutes with every linear map preserving the two
families. The index set can be infinite. -/
theorem simultaneous_natural {N : Type*} [AddCommGroup N] [Module R N]
    {P' Q' : ι → Submodule R N} (f : M →ₗ[R] N)
    (hp : ∀ i, P i ≤ (P' i).comap f) (hq : ∀ i, Q i ≤ (Q' i).comap f)
    (x : (⨅ i, P i).Subquotient (⨅ i, Q i)) (i : ι) :
    simultaneous P' Q' (map f
      (by rw [comap_iInf]; exact iInf_mono hp)
      (by rw [comap_iInf]; exact iInf_mono hq) x) i =
      map f (hp i) (hq i) (simultaneous P Q x i) := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  simp only [map_mk, simultaneous_mk]

section BaseChange

variable {R S M : Type*} [CommRing R] [Ring S] [Algebra R S]
    [AddCommGroup M] [Module R M] {P Q : ι → Submodule R M}

variable (S) in
/-- Specify the canonical quotient module structure when the recomputed grades
occur in a dependent product. -/
scoped instance recomputedGradeModule (P Q : Submodule R M) :
    Module S ((P.baseChange S).Subquotient (Q.baseChange S)) :=
  Submodule.Quotient.module _

/-- For a finite family with independent lifts, scalar extension commutes with
the intersection of the numerators as soon as it commutes with that of the
denominators. The denominator intersection need only lie in the numerator
intersection. -/
theorem IndependentLifts.baseChange_iInf [Finite ι] (h : IndependentLifts P Q)
    (hle : (⨅ i, Q i) ≤ ⨅ i, P i)
    (hq : (⨅ i, Q i).baseChange S = ⨅ i, (Q i).baseChange S) :
    (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  classical
  let := Fintype.ofFinite ι
  refine le_antisymm (le_iInf fun i ↦ baseChange_mono S (iInf_le P i)) ?_
  intro x hx
  have hi (i : ι) := baseChange_mono S (h i) ((mem_iInf _).mp hx i)
  simp only [baseChange_sup, mem_sup] at hi
  choose y hy z hz he using hi
  have hm : x - ∑ i, y i ∈ (⨅ i, Q i).baseChange S := by
    rw [hq, mem_iInf]
    intro i
    rw [← Finset.add_sum_erase _ y (Finset.mem_univ i), ← sub_sub, ← he i, add_sub_cancel_left]
    refine ((Q i).baseChange S).sub_mem (hz i) (sum_mem fun j hj ↦ ?_)
    have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hle' : ((⨅ k, P k) ⊓ ⨅ k, ⨅ _ : k ≠ j, Q k) ≤ Q i :=
      inf_le_right.trans (iInf₂_le i hji)
    exact baseChange_mono S hle' (hy j)
  have hy' : ∑ i, y i ∈ (⨅ i, P i).baseChange S :=
    sum_mem fun i _ ↦ baseChange_mono S
      (inf_le_left (a := ⨅ k, P k) (b := ⨅ j, ⨅ _ : j ≠ i, Q j)) (hy i)
  simpa only [sub_add_cancel] using add_mem (baseChange_mono S hle hm) hy'

end BaseChange

end Submodule.Subquotient
