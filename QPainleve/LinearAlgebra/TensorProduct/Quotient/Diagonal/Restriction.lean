/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic

/-! # Restricting further conditions to a tensor product of intersections -/

public section

open LinearMap TensorProduct Function

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → Submodule R M} (S : Type*) [Ring S] [Algebra R S]

local notation "H" => (⨅ i, P i)
local notation "U" => (⨅ i, Submodule.baseChange S (P i))

variable [Finite ι] [Module.Flat R (∀ i, M ⧸ P i)]
    (hs : Surjective (LinearMap.pi fun i ↦ (P i).mkQ))

/-- The tensor of the solution module identifies with the solutions over S
when the diagonal is onto and its target is flat. -/
noncomputable def iInfEquivOfSurjectivePiMkQ : S ⊗[R] ↥H ≃ₗ[S] ↥U :=
  iInfEquivOfEq S (baseChange_iInf_of_surjective_pi_mkQ S P hs)
    ((isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S)

@[simp] theorem iInfEquivOfSurjectivePiMkQ_tmul (s : S) (x : ↥H) :
    (iInfEquivOfSurjectivePiMkQ S hs (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val :=
  iInfEquivOfEq_tmul S _ _ s x

@[simp] theorem subtype_comp_iInfEquivOfSurjectivePiMkQ :
    (U).subtype ∘ₗ (iInfEquivOfSurjectivePiMkQ S hs).toLinearMap = (H).subtype.baseChange S :=
  subtype_comp_iInfEquivOfEq S _ _

/-- A transverse condition restricts to the same submodule before or
after the canonical comparison of solution modules. -/
theorem comap_iInfEquivOfSurjectivePiMkQ_of_sup_eq_top
    {W : Submodule R M} (h : (H) ⊔ W = ⊤) :
    ((W.baseChange S).comap (U).subtype).comap (iInfEquivOfSurjectivePiMkQ S hs).toLinearMap =
      (W.comap (H).subtype).baseChange S :=
  comap_iInfEquivOfEq_of_sup_eq_top S _ _ h

/-- The formula on pure tensors determines the comparison. -/
theorem eq_iInfEquivOfSurjectivePiMkQ (e : S ⊗[R] ↥H ≃ₗ[S] ↥U)
    (h : ∀ s x, (e (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val) :
    e = iInfEquivOfSurjectivePiMkQ S hs := by
  apply LinearEquiv.toLinearMap_injective
  ext x
  simp [h]

end Submodule
