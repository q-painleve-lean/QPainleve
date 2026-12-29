/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate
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

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    (S : Type*) [CommRing S] [Algebra R S]

/-- Extend an entire scalar flag by taking the images of the stages. -/
theorem baseChange {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)
    (hp : Function.Injective (P.subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
      (Q.baseChange S) (P.baseChange S) (fun j ↦ (F j).baseChange S) := by
  have hi (j : Fin (n + 1)) : Function.Injective ((F j).subtype.lTensor S) := by
    rw [← subtype_comp_inclusion _ _ (H.mem_Icc j).2, LinearMap.lTensor_comp]
    exact hp.comp ((H.isPure_inclusion j).lTensor_injective S)
  let e (i : Fin n) := baseChangeSubquotientEquiv (hi i.succ)
    (Or.inl (H.monotone (Fin.castSucc_le_succ i)))
  refine ⟨congrArg _ H.first, congrArg _ H.last, fun _ _ h ↦ baseChange_mono S (H.monotone h),
    ?_, ?_, ?_, ?_⟩
  · intro i
    have := H.finite i
    exact Module.Finite.equiv (e i)
  · intro i
    have := H.projective i
    exact Module.Projective.of_equiv (e i)
  · intro i p
    have := H.finite i
    have := H.projective i
    rw [← Module.rankAtStalk_eq_of_equiv (e i), Module.rankAtStalk_baseChange]
    exact H.rank i _
  · exact fun i x hx ↦ baseChange_apply_sub_smul_mem S (c i) (H.scalar i) hx

/-- A flag with only rank-zero steps stays stationary over any scalar extension.
The upper endpoint need not remain embedded. -/
theorem baseChange_of_rank_eq_zero {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) (hd : ∀ i, d i = 0) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
      (Q.baseChange S) (P.baseChange S) (fun j ↦ (F j).baseChange S) := by
  have he (i : Fin n) :
      Subsingleton (((F i.succ).baseChange S).Subquotient ((F i.castSucc).baseChange S)) :=
    Subquotient.subsingleton_iff.mpr (baseChange_mono S (H.eq_of_rank_eq_zero (hd i)).le)
  refine ⟨congrArg _ H.first, congrArg _ H.last, fun _ _ h ↦ baseChange_mono S (H.monotone h),
    fun i ↦ ?_, fun i ↦ ?_, fun i q ↦ ?_, fun i _ hx ↦
      baseChange_apply_sub_smul_mem S (c i) (H.scalar i) hx⟩
  · have := he i
    infer_instance
  · have := he i
    infer_instance
  · have := he i
    rw [Module.rankAtStalk_eq_zero_of_subsingleton, hd]
    rfl

open Subquotient

/-- Transport the flag to the quotient of the extended endpoints. The
operator here is induced directly by the extended ambient operator. -/
theorem baseChange_subquotient (h : Q ≤ P) (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T)
    {A : Fin (n + 1) → Submodule R (P.Subquotient Q)}
    (H : IsScalarFlag (Subquotient.map T hp hq) c d ⊥ ⊤ A)
    (hP : Function.Injective (P.subtype.lTensor S)) :
    IsScalarFlag (Subquotient.map (T.baseChange S) (p := P.baseChange S) (q := Q.baseChange S)
      (p' := P.baseChange S) (q' := Q.baseChange S)
      (fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := P) (fun _ hx ↦ hp hx) hx)
      (fun _ hx ↦ baseChange_apply_mem_baseChange (f := T) (Q := Q) (fun _ hx ↦ hq hx) hx))
      (fun i ↦ algebraMap R S (c i)) d ⊥ ⊤
      (fun j ↦ ((A j).baseChange S).map
        (baseChangeSubquotientEquiv hP (Or.inl h)).toLinearMap) := by
  apply (isScalarFlag_intermediate_iff (baseChange_mono S h) _ _ _ _ _ _).mp
  simp only [← baseChange_intermediate]
  exact ((isScalarFlag_intermediate_iff h T hp hq c d A).mpr H).baseChange S hP

end Submodule.IsScalarFlag
