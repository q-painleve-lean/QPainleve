/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.LengthIndex
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Length.Free

/-! # Dimensions of the steps induced on a subspace -/

public section

open Module

namespace Submodule

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] {n : ℕ}

/-- Comparable subspaces with finite interval are commensurable. -/
theorem Commensurable.of_le_of_finite {L U : Submodule K M} (h : L ≤ U)
    (hf : Module.Finite K (U.Subquotient L)) : L.Commensurable U := by
  refine commensurable_iff_finite.mpr ⟨?_, hf⟩
  rw [comap_subtype_eq_top.mpr h]
  infer_instance

variable {F : Fin (n + 1) → Submodule K M}
    (hm : Monotone F) (hf : ∀ i : Fin n, Module.Finite K ((F i.succ).Subquotient (F i.castSucc)))

include hm hf in
/-- Each contribution to the change of an induced filtration can be
computed on its corresponding finite subquotient. The subspace need not
surject onto the original grades. -/
theorem lengthIndex_inf_eq_sum_finrank (S : Submodule K M) :
    lengthIndex (S ⊓ F (Fin.last n)) (S ⊓ F 0) =
      ∑ i : Fin n, (finrank K ((S ⊓ F i.succ).Subquotient (S ⊓ F i.castSucc)) : ℤ) := by
  have hc (i : Fin n) := Commensurable.of_le_of_finite
    (hm (Fin.castSucc_le_succ i)) (hf i)
  rw [lengthIndex_eq_sum_succ (F := fun j ↦ S ⊓ F j)
    (fun i ↦ (Commensurable.refl _).inf (hc i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lengthIndex_of_le (inf_le_inf_left S (hm (Fin.castSucc_le_succ i))),
    toNat_length_eq_finrank]

end Submodule
