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

/-- A scalar step extends over any algebra for which the upper submodule stays embedded. -/
theorem IsScalarStep.baseChange {a : R} {r : ℕ} (f : IsScalarStep T a r Q P)
    (hp : Function.Injective (P.subtype.lTensor S)) :
    IsScalarStep (T.baseChange S) (algebraMap R S a) r (Q.baseChange S) (P.baseChange S) := by
  have := f.finite
  have := f.projective
  let e := baseChangeSubquotientEquiv hp (Or.inl f.le)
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
  by_cases hd : d i = 0
  · have h := baseChange_mono S (H.eq_of_rank_eq_zero hd).le
    have : Subsingleton (((F i.succ).baseChange S).Subquotient ((F i.castSucc).baseChange S)) :=
      Subquotient.subsingleton_iff.mpr h
    refine ⟨baseChange_mono S (H.monotone (Fin.castSucc_le_succ i)), inferInstance,
      inferInstance, ?_, fun _ hx ↦ baseChange_apply_sub_smul_mem S (c i) (H.scalar i) hx⟩
    intro p
    rw [hd, (Module.rankAtStalk_eq_zero_iff_subsingleton (R := S)).mpr this]
    rfl
  exact ((isScalarFlag_iff_forall_step.mp H).2.2 i).baseChange S
    (H.injective_lTensor_subtype (hp ⟨i, hd⟩) i.succ)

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
