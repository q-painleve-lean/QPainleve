/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Exchange.Flag
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Naturality
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.RingTheory.Grassmannian.ScalarSteps.BaseChange

/-! # Exchange in a flag commutes with arbitrary scalar extension -/

public section

open Module Grassmannian Submodule.Subquotient
open scoped Module.Grassmannian

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Exchange remains admissible in the recomputed interval provided
that the inclusion of its upper endpoint stays injective. -/
theorem _root_.Module.Grassmannian.CanExchange.subquotient_baseChange (hUV : U ≤ V)
    (hv : V ≤ V.comap T) (hu : U ≤ U.comap T)
    (h : CanExchange (Subquotient.map T hv hu) a b r s)
    (hi : Function.Injective (V.subtype.lTensor S)) :
    CanExchange (Subquotient.map (T.baseChange S) (baseChange_le_comap_baseChange S hv)
      (baseChange_le_comap_baseChange S hu)) (algebraMap R S a) (algebraMap R S b) r s := by
  apply (h.baseChange S).congr (baseChangeSubquotientEquiv hi (Or.inl hUV))
  intro x
  exact DFunLike.congr_fun
    (baseChangeSubquotientEquiv_comp_map S T hv hu hi (.inl hUV) hi (.inl hUV)) x

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) {i j : Fin n} (hij : i.succ = j.castSucc)
    (hv : F j.succ ≤ (F j.succ).comap T) (hu : F i.castSucc ≤ (F i.castSucc).comap T)

include H hij

/-- The updated stage commutes with scalar extension even in the
kernel case. Only the top inclusion of the flag is required to stay monic. -/
theorem baseChange_exchangeStep
    (h : CanExchange (Subquotient.map T hv hu) (c i) (c j) (d i) (d j))
    (hp : Function.Injective (P.subtype.lTensor S)) :
    (exchangeStep T (c i) (c j) (d i) (d j) (F i.castSucc) (F j.succ)).baseChange S =
      exchangeStep (T.baseChange S) (algebraMap R S (c i)) (algebraMap R S (c j)) (d i) (d j)
        ((F i.castSucc).baseChange S) ((F j.succ).baseChange S) := by
  have hi : Function.Injective ((F j.succ).subtype.lTensor S) := by
    rw [← subtype_comp_inclusion _ _ (H.mem_Icc j.succ).2, LinearMap.lTensor_comp]
    exact hp.comp ((H.isPure_inclusion j.succ).lTensor_injective S)
  have he := h.subquotient_baseChange S
    (H.monotone (i.castSucc_le_succ.trans (hij.le.trans j.castSucc_le_succ))) hv hu hi
  apply ((H.baseChange S hp).exchange_iff hij _ _ he _).mp
  have ht := ((H.exchange_iff hij hv hu h _).mpr rfl).baseChange S hp
  erw [← Function.comp_update (fun Z : Submodule R M ↦ Z.baseChange S) F i.succ
    (exchangeStep T (c i) (c j) (d i) (d j) (F i.castSucc) (F j.succ))]
  exact ht

end IsScalarFlag

end Submodule
