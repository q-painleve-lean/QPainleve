/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Naturality
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.BaseChange
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Map

/-! # The admissible exchange locus on an interval after scalar extension -/

public section

open Submodule
open scoped Module.Grassmannian

namespace Module.Grassmannian.CanExchange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U V : Submodule R M} (S : Type*) [CommRing S] [Algebra R S]

/-- Exchange remains admissible in the recomputed interval provided
that the inclusion of its upper endpoint stays injective. -/
theorem subquotient_baseChange (hUV : U ≤ V)
    (hv : V ≤ V.comap T) (hu : U ≤ U.comap T)
    (h : CanExchange (Subquotient.map T hv hu) a b r s)
    (hi : Function.Injective (V.subtype.lTensor S)) :
    CanExchange (Subquotient.map (T.baseChange S) (baseChange_le_comap_baseChange S hv)
      (baseChange_le_comap_baseChange S hu)) (algebraMap R S a) (algebraMap R S b) r s := by
  apply (h.baseChange S).congr (baseChangeSubquotientEquiv hi (Or.inl hUV))
  intro x
  exact DFunLike.congr_fun
    (baseChangeSubquotientEquiv_comp_map S T hv hu hi (.inl hUV) hi (.inl hUV)) x

end Module.Grassmannian.CanExchange
