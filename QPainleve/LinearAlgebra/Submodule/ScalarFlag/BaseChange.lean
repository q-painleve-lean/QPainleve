/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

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
    induction j using Fin.reverseInduction with
    | last => rwa [H.last]
    | cast i ih =>
      have h := H.monotone (Fin.castSucc_le_succ i)
      have := H.projective i
      have he : Function.Exact (inclusion h) ((F i.castSucc).comap (F i.succ).subtype).mkQ := by
        rw [LinearMap.exact_iff, ker_mkQ, range_inclusion]
      have hι := LinearMap.isPure_of_exact_of_flat (inclusion_injective h) he (mkQ_surjective _)
      rw [show (F i.castSucc).subtype = (F i.succ).subtype ∘ₗ inclusion h from rfl,
        LinearMap.lTensor_comp]
      exact ih.comp (hι.lTensor_injective S)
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
  · intro i x hx
    have hs := baseChange_apply_mem_baseChange (f := T - c i • LinearMap.id)
      (Q := F i.castSucc) (H.scalar i) hx
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id] at hs
    rw [algebraMap_smul]
    exact hs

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
