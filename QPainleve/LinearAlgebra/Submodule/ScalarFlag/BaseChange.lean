/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Step
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Pair
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intersection
import QPainleve.LinearAlgebra.TensorProduct.Submodule

/-!
# Scalar flags after change of base

Tensor injectivity of the numerator propagates down the chain. Consequently the
successive quotients and their ranks are preserved even over a nonflat
extension, both inside the module and in the recomputed subquotient.
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    (S : Type*) [CommRing S] [Algebra R S]

open scoped TensorProduct

/-- Extending a scalar step requires injectivity on its upper submodule only in
nonzero rank. A rank-zero step remains stationary over every algebra. -/
theorem IsScalarStep.baseChange {a : R} {r : ℕ} (f : IsScalarStep T a r Q P)
    (hp : r ≠ 0 → Function.Injective (P.subtype.lTensor S)) :
    IsScalarStep (T.baseChange S) (algebraMap R S a) r (Q.baseChange S) (P.baseChange S) := by
  have := f.finite
  have := f.projective
  let e : S ⊗[R] P.Subquotient Q ≃ₗ[S] (P.baseChange S).Subquotient (Q.baseChange S) := by
    by_cases hr : r = 0
    · have h := eq_of_rankAtStalk_subquotient_eq_zero f.le (funext fun x ↦ (f.rank x).trans hr)
      have := Subquotient.subsingleton_iff.mpr h.le
      have := Subquotient.subsingleton_iff.mpr (baseChange_mono S h.le)
      exact LinearEquiv.ofSubsingleton _ _
    exact baseChangeSubquotientEquiv (hp hr) (Or.inl f.le)
  refine ⟨baseChange_mono S f.le, Module.Finite.equiv e, Module.Projective.of_equiv e, ?_,
    fun _ hx ↦ baseChange_apply_sub_smul_mem S a f.scalar hx⟩
  intro p
  rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_baseChange]
  exact f.rank _

namespace IsScalarFlag

/-- Tensor injectivity at the top of a scalar flag propagates to every stage. -/
theorem injective_lTensor_subtype {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)
    {A : Type*} [AddCommGroup A] [Module R A] (hp : Function.Injective (P.subtype.lTensor A))
    (j : Fin (n + 1)) : Function.Injective ((F j).subtype.lTensor A) :=
  injective_lTensor_subtype_of_isPure_inclusion (H.isPure_inclusion j) hp

/-- Extend a scalar flag by taking the images of its stages. Injectivity on
the upper endpoint is needed only if some step has nonzero rank. -/
theorem baseChange {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)
    (hp : (∃ i, d i ≠ 0) → Function.Injective (P.subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
      (Q.baseChange S) (P.baseChange S) (fun j ↦ (F j).baseChange S) := by
  refine isScalarFlag_iff_forall_step.mpr ⟨congrArg _ H.first, congrArg _ H.last, fun i ↦ ?_⟩
  exact ((isScalarFlag_iff_forall_step.mp H).2.2 i).baseChange S
    (fun hd ↦ H.injective_lTensor_subtype (hp ⟨i, hd⟩) i.succ)

/-- Intersect an extended flag with an invariant submodule whose sum with
the lower endpoint contains the upper endpoint. -/
theorem baseChange_inf {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)
    {W : Submodule R M} (hs : P ≤ Q ⊔ W) (hw : W ≤ W.comap T)
    (hp : (∃ i, d i ≠ 0) → Function.Injective (P.subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
      (Q.baseChange S ⊓ W.baseChange S) (P.baseChange S ⊓ W.baseChange S)
      (fun i ↦ (F i).baseChange S ⊓ W.baseChange S) := by
  apply (H.baseChange S hp).inf
  · exact fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := W) (fun _ hy ↦ hw hy) hx
  · rw [← baseChange_sup]
    exact baseChange_mono S hs

/-- If the lower endpoint spans with a submodule of flat quotient and the upper
endpoint stays embedded, each stage intersection commutes with base change. -/
theorem isBaseChange_toBaseChangeInf {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) {W : Submodule R M} (htop : Q ⊔ W = ⊤)
    [Module.Flat R (M ⧸ W)] (hp : Function.Injective (P.subtype.lTensor S))
    (i : Fin (n + 1)) : IsBaseChange S (toBaseChangeInf S (F i) W) :=
  Submodule.isBaseChange_toBaseChangeInf (top_unique
    (htop.ge.trans (sup_le_sup_right (H.mem_Icc i).1 _))) (H.injective_lTensor_subtype hp i)

open Subquotient

/-- Transport the flag to the quotient of the extended endpoints. The
operator here is induced directly by the extended ambient operator. -/
theorem baseChange_subquotient (h : Q ≤ P) (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T)
    {A : Fin (n + 1) → Submodule R (P.Subquotient Q)}
    (H : IsScalarFlag (Subquotient.map T hp hq) c d ⊥ ⊤ A)
    (hP : Function.Injective (P.subtype.lTensor S)) :
    IsScalarFlag (Subquotient.map (T.baseChange S) (p := P.baseChange S) (q := Q.baseChange S)
      (p' := P.baseChange S) (q' := Q.baseChange S)
      (fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := P) (fun _ hz ↦ hp hz) hx)
      (fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := Q) (fun _ hz ↦ hq hz) hx))
      (fun i ↦ algebraMap R S (c i)) d ⊥ ⊤
      (fun j ↦ ((A j).baseChange S).map
        (baseChangeSubquotientEquiv hP (Or.inl h)).toLinearMap) := by
  apply (isScalarFlag_intermediate_iff (baseChange_mono S h) _ _ _ _ _ _).mp
  simp only [← baseChange_intermediate]
  exact ((isScalarFlag_intermediate_iff h T hp hq c d A).mpr H).baseChange S (fun _ ↦ hP)

end IsScalarFlag

end Submodule
