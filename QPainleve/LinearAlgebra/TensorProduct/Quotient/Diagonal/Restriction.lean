/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Preimage
import TauCeti.LinearAlgebra.Submodule.Transversality

/-! # Restricting further conditions to a tensor product of intersections -/

public section

open LinearMap TensorProduct Function

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → Submodule R M} (S : Type*) [Ring S] [Algebra R S]

local notation "H" => (⨅ i, P i)
local notation "U" => (⨅ i, Submodule.baseChange S (P i))

/-- The canonical identification with the recomputed intersection carries
every further condition transverse to the original intersection to its
restriction after scalar extension. The coefficient algebra need not be flat. -/
theorem comap_iInfEquivOfEq_of_sup_eq_top
    (he : (H).baseChange S = U) (hi : Injective ((H).subtype.lTensor S))
    {W : Submodule R M} (h : (H) ⊔ W = ⊤) :
    ((W.baseChange S).comap (U).subtype).comap (iInfEquivOfEq S he hi).toLinearMap =
      (W.comap (H).subtype).baseChange S := by
  have hc : (U).subtype ∘ₗ (iInfEquivOfEq S he hi).toLinearMap = (H).subtype.baseChange S := by
    ext x
    simp
  rw [← comap_comp, hc, baseChange_comap_of_surjective_mkQ_comp S W _ (by
    rw [surjective_mkQ_comp_subtype_iff, codisjoint_iff, sup_comm]
    exact h)]

/-- For a solvable system of equations with flat principal parts, the
intersection commutes with arbitrary scalar extension, including all
additional cuts transverse to the intersection. The identification
is characterized by the formula on pure tensors. -/
theorem existsUnique_iInfEquiv_of_surjective_pi_mkQ [Finite ι]
    [Module.Flat R (∀ i, M ⧸ P i)] (hs : Surjective (LinearMap.pi fun i ↦ (P i).mkQ)) :
    ∃! e : S ⊗[R] ↥H ≃ₗ[S] ↥U,
      (∀ s x, (e (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val) ∧
        ∀ W : Submodule R M, (H) ⊔ W = ⊤ →
          ((W.baseChange S).comap (U).subtype).comap e.toLinearMap =
            (W.comap (H).subtype).baseChange S := by
  have he := baseChange_iInf_of_surjective_pi_mkQ S P hs
  have hi := (isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S
  refine ⟨iInfEquivOfEq S he hi, ⟨iInfEquivOfEq_tmul S he hi,
    fun _ h ↦ comap_iInfEquivOfEq_of_sup_eq_top S he hi h⟩, ?_⟩
  intro e h
  apply LinearEquiv.toLinearMap_injective
  ext x
  simp [h.1]

end Submodule
