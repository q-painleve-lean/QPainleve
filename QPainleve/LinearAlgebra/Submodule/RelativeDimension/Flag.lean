/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Lattice.LengthIndex
import TauCeti.RingTheory.Length.Free

/-! # Dimensions of the steps induced on a subspace -/

public section

open Module

namespace Submodule

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] {n : ℕ}

variable {F : Fin (n + 1) → Submodule K M}
    (hm : Monotone F) (hf : ∀ i : Fin n, Module.Finite K ((F i.succ).Subquotient (F i.castSucc)))

include hm hf

/-- A monotone flag with finite factors has commensurable endpoints. -/
theorem Commensurable.of_flag : (F 0).Commensurable (F (Fin.last n)) :=
  .of_succ (fun i ↦ .of_le_of_finite (hm (Fin.castSucc_le_succ i)) (hf i)) _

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

/-- The signed index of the endpoints is the sum of the dimensions of
the finite factors, without a finiteness assumption on the initial step. -/
theorem lengthIndex_eq_sum_finrank :
    lengthIndex (F (Fin.last n)) (F 0) =
      ∑ i : Fin n, (finrank K ((F i.succ).Subquotient (F i.castSucc)) : ℤ) := by
  have hs := lengthIndex_inf_eq_sum_finrank hm hf ⊤
  simp only [top_inf_eq] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [top_inf_eq, top_inf_eq]

end Submodule
