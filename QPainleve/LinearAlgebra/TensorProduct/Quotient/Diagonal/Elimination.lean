/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Eliminating principal parts before scalar extension -/

public section

open Function TensorProduct LinearMap

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) (p : ι → Prop) (S : Type*) [Ring S] [Algebra R S]

local notation "I" => Subtype p
local notation "J" => {i // ¬p i}
local notation "H" => (⨅ i : I, P (Subtype.val i))
local notation "Residual" => (fun i : J ↦ comap (Submodule.subtype H) (P (Subtype.val i)))
local notation "U" => (⨅ i : I, Submodule.baseChange S (P (Subtype.val i)))
local notation "D" => (LinearMap.pi fun i ↦ mkQ (Submodule.baseChange S (P i)))
local notation "E" => (LinearMap.pi fun i : J ↦ mkQ (Submodule.baseChange S ((Residual) i)))

attribute [local instance] Submodule.extendedGroup

/-- A solvable block can be eliminated before a given scalar extension
if its kernel stays embedded and restriction preserves the remaining
principal parts. Both finiteness of defects and the index are preserved. -/
theorem finite_iff_and_index_pi_mkQ_baseChange_comap_subtype_of_injective [Finite I]
    (hs : Surjective (LinearMap.pi fun i : I ↦ (P i.val).mkQ))
    (hi : Injective ((H).subtype.lTensor S))
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) :
    letI : AddCommGroup (S ⊗[R] ↥H) := TensorProduct.addCommGroup
    (Module.Finite S (ker D) ∧
        Module.Finite S ((∀ i, (S ⊗[R] M) ⧸ (P i).baseChange S) ⧸ LinearMap.range D) ↔
      Module.Finite S (ker E) ∧
        Module.Finite S ((∀ i : J, (S ⊗[R] ↥H) ⧸ ((Residual) i).baseChange S) ⧸
          LinearMap.range E)) ∧
      (D).index = (E).index := by
  have he := baseChange_iInf_of_surjective_pi_mkQ S _ hs
  let e := iInfEquivOfEq S he hi
  have hh (i : J) : (U) ⊔ (P i.val).baseChange S = ⊤ := by
    rw [← he, ← baseChange_sup, ht i, baseChange_top]
  obtain ⟨hf, hidx⟩ := finite_iff_and_index_pi_mkQ_comap_subtype
    (fun i ↦ (P i).baseChange S) p (surjective_pi_mkQ_baseChange S _ hs) hh
  obtain ⟨hf', hi'⟩ := finite_iff_and_index_pi_mkQ_of_equiv
    (fun i : J ↦ ((P i.val).baseChange S).comap (U).subtype) e
    (Q := fun i ↦ ((Residual) i).baseChange S)
    fun i ↦ (comap_iInfEquivOfEq_of_sup_eq_top S he hi (ht i)).symm
  exact ⟨hf.trans hf'.symm, hidx.trans hi'.symm⟩

/-- Eliminate a solvable group of rows with flat principal parts, then
extend the induced conditions on its kernel. If the restriction loses no
individual principal parts, the two diagonals have finite defects under
the same conditions and their indices agree. -/
theorem finite_iff_and_index_pi_mkQ_baseChange_comap_subtype [Finite I]
    [Module.Flat R (∀ i : I, M ⧸ P i.val)]
    (hs : Surjective (LinearMap.pi fun i : I ↦ (P i.val).mkQ))
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) :
    letI : AddCommGroup (S ⊗[R] ↥H) := TensorProduct.addCommGroup
    (Module.Finite S (ker D) ∧
        Module.Finite S ((∀ i, (S ⊗[R] M) ⧸ (P i).baseChange S) ⧸ LinearMap.range D) ↔
      Module.Finite S (ker E) ∧
        Module.Finite S ((∀ i : J, (S ⊗[R] ↥H) ⧸ ((Residual) i).baseChange S) ⧸
          LinearMap.range E)) ∧
      (D).index = (E).index := by
  exact finite_iff_and_index_pi_mkQ_baseChange_comap_subtype_of_injective P p S hs
    ((isPure_iInf_of_surjective_pi_mkQ hs).lTensor_injective S) ht

end Submodule
