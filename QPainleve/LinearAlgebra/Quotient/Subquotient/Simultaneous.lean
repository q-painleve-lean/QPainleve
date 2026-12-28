/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.IndependentLifts
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient
import QPainleve.LinearAlgebra.TensorProduct.Pi
import QPainleve.LinearAlgebra.TensorProduct.Submodule
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Scalar extension of simultaneous subquotients

Independent lifts pass the intersection comparison from denominators to numerators.
The coordinate quotients then detect the kernel on the simultaneous quotient.
-/

public noncomputable section

namespace Submodule.Subquotient

variable {ι : Type*}

section BaseChange

variable {R S M : Type*} [CommSemiring R] [Ring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] {P Q : ι → Submodule R M}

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
  rw [independentLifts_iff] at h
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

section Recomputed

open TensorProduct
open LinearMap (ker comp_apply baseChange_tmul mem_ker lTensor_comp ker_baseChange_of_surjective)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
    {P Q : ι → Submodule R M} (h : IndependentLifts P Q) (S : Type*) [Ring S] [Algebra R S]
    (hle : ∀ i, Q i ≤ P i)
    (hi : ∀ i, Q i < P i → Function.Injective ((P i).subtype.lTensor S))
    (hq : (⨅ i, Q i).baseChange S = ⨅ i, (Q i).baseChange S)

local notation "L" => (⨅ i, P i)
local notation "U" => (⨅ i, Q i)

include h hle hi hq in
private theorem ker_recomputedProjection :
    letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
    ker ((((U).baseChange S).comap ((L).baseChange S).subtype).mkQ ∘ₗ (L).toBaseChange S) =
      ker (((U).comap (L).subtype).mkQ.baseChange S) := by
  apply le_antisymm
  · intro y hy
    rw [mem_ker, comp_apply, mkQ_apply, Quotient.mk_eq_zero, mem_comap, subtype_apply,
      show ((L).toBaseChange S y).val = (L).subtype.baseChange S y from rfl, hq] at hy
    rw [mem_ker]
    apply (LinearEquiv.baseChange R S _ _ (simultaneousEquiv P Q h)).injective
    apply (piRightBaseChange R S (fun i ↦ (P i).Subquotient (Q i))).injective
    rw [_root_.map_zero, _root_.map_zero]
    funext i
    by_cases hz : P i ≤ Q i
    · have : Subsingleton ((P i).Subquotient (Q i)) := Subquotient.subsingleton_iff.mpr hz
      exact Subsingleton.elim _ _
    let u := inclusion (iInf_le P i)
    let N := (Q i).comap (P i).subtype
    have hc : LinearMap.proj i ∘ₗ (simultaneousEquiv P Q h).toLinearMap ∘ₗ
        ((U).comap (L).subtype).mkQ = N.mkQ ∘ₗ u := by
      ext x
      simp only [comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, mkQ_apply,
        simultaneousEquiv_apply, simultaneous_mk]
      rfl
    rw [piRightBaseChange_apply]
    change (LinearMap.proj i).baseChange S
      ((simultaneousEquiv P Q h).toLinearMap.baseChange S
        (((U).comap (L).subtype).mkQ.baseChange S y)) = 0
    rw [← comp_apply, ← LinearMap.baseChange_comp, ← comp_apply, ← LinearMap.baseChange_comp,
      LinearMap.comp_assoc, hc, LinearMap.baseChange_eq_lTensor, lTensor_comp, comp_apply,
      mkQ_lTensor_eq_zero_iff (hle i) (hi i (lt_of_le_not_ge (hle i) hz)),
      ← comp_apply, ← lTensor_comp, subtype_comp_inclusion]
    exact (mem_iInf _).mp hy i
  · rw [ker_baseChange_of_surjective S _ ((U).comap (L).subtype).mkQ_surjective, ker_mkQ,
      baseChange_le_iff_le_comap]
    intro x hx
    rw [mem_comap, restrictScalars_mem, mem_ker, comp_apply, mkQ_apply,
      Quotient.mk_eq_zero, mem_comap, subtype_apply, TensorProduct.mk_apply, coe_toBaseChange_tmul]
    exact tmul_mem_baseChange_of_mem 1 hx

/-- Compare the quotient of recomputed intersections with the tensor of the
original quotient. Only numerators of nonzero coordinate quotients must remain
embedded. No such condition is needed on their intersection. -/
def IndependentLifts.recomputedEquiv :
    (⨅ i, (P i).baseChange S).Subquotient (⨅ i, (Q i).baseChange S) ≃ₗ[S]
      S ⊗[R] (L).Subquotient (U) :=
  letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
  let f := (((U).baseChange S).comap ((L).baseChange S).subtype).mkQ ∘ₗ (L).toBaseChange S
  let g := ((U).comap (L).subtype).mkQ.baseChange S
  have hf : Function.Surjective f :=
    (((U).baseChange S).comap ((L).baseChange S).subtype).mkQ_surjective.comp
      ((L).toBaseChange_surjective S)
  have hg : Function.Surjective g :=
    LinearMap.baseChange_surjective S ((U).comap (L).subtype).mkQ_surjective
  (subquotientEquivOfEq _ _ _ _ hq (h.baseChange_iInf (iInf_mono hle) hq)).symm.trans
    (f.equivOfSurjectiveOfKerEq g hf hg (ker_recomputedProjection h S hle hi hq))

/-- The comparison takes the recomputed class of a pure tensor to the tensor
of the original class. -/
@[simp] theorem IndependentLifts.recomputedEquiv_mk_tmul (a : S) (x : ↥(⨅ i, P i)) :
    h.recomputedEquiv S hle hi hq
      (Submodule.Quotient.mk
        (⟨a ⊗ₜ[R] x.val, (mem_iInf _).mpr fun j ↦
          baseChange_mono S (iInf_le P j) (tmul_mem_baseChange_of_mem a x.property)⟩ :
          ↥(⨅ i, (P i).baseChange S))) = a ⊗ₜ[R] Submodule.Quotient.mk x := by
  simp only [recomputedEquiv, LinearEquiv.trans_apply, subquotientEquivOfEq_symm_mk]
  erw [LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ (a ⊗ₜ[R] x),
    baseChange_tmul, mkQ_apply]

end Recomputed

end Submodule.Subquotient
