/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Variation.Stability
public import QPainleve.LinearAlgebra.Submodule.RelativeDimension.Flag

/-! # The stability test in the successive factors of two flags -/

public section

open LinearMap Module

namespace Submodule

variable {ι Λ K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Fintype ι]
    {A : Λ → Module.End K M} {n m : ι → ℕ}
    {F : ∀ i, Fin (n i + 1) → Submodule K M}
    {G : ∀ i, Fin (m i + 1) → Submodule K M}

/-- The two flags can have different lengths and orders. Each summand
counts the dimension contributed by the test subspace to the indicated
factor. Only their bottom steps must agree. -/
theorem HasFiniteDiagonalDefects.isIndexStable_iff_of_flags
    (h : HasFiniteDiagonalDefects A (fun i ↦ F i (Fin.last (n i))))
    (he : ∀ i, F i 0 = G i 0) (hm : ∀ i, Monotone (F i)) (hm' : ∀ i, Monotone (G i))
    (hf : ∀ i (r : Fin (n i)), Module.Finite K ((F i r.succ).Subquotient (F i r.castSucc)))
    (hg : ∀ i (r : Fin (m i)), Module.Finite K ((G i r.succ).Subquotient (G i r.castSucc))) :
    IsIndexStable A (fun i ↦ G i (Fin.last (m i))) ↔
      ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
        diagonalIndex (fun i ↦ F i (Fin.last (n i))) S + (∑ i,
          ((∑ r : Fin (m i), (finrank K ((S ⊓ G i r.succ).Subquotient (S ⊓ G i r.castSucc)) : ℤ)) -
            ∑ r : Fin (n i), (finrank K ((S ⊓ F i r.succ).Subquotient (S ⊓ F i r.castSucc)) : ℤ)))
          ≤ 0 := by
  have hp (i) := Commensurable.of_succ (F := F i) (fun r ↦
    .of_le_of_finite (hm i (Fin.castSucc_le_succ r)) (hf i r)) (Fin.last _)
  have hq (i) : (F i 0).Commensurable (G i (Fin.last _)) := by
    rw [he]
    exact Commensurable.of_succ (F := G i) (fun r ↦
      .of_le_of_finite (hm' i (Fin.castSucc_le_succ r)) (hg i r)) (Fin.last _)
  rw [h.isIndexStable_iff (fun i ↦ (hp i).symm.trans (hq i))]
  refine forall_congr' fun S ↦ ?_
  have hi (i) : lengthIndex (S ⊓ G i (Fin.last _)) (S ⊓ F i (Fin.last _)) =
      lengthIndex (S ⊓ G i (Fin.last _)) (S ⊓ G i 0) -
        lengthIndex (S ⊓ F i (Fin.last _)) (S ⊓ F i 0) := by
    rw [sub_eq_add_neg, neg_lengthIndex, ← he]
    exact (((Commensurable.refl S).inf (hq i).symm).lengthIndex_add_lengthIndex
      ((Commensurable.refl _).inf (hp i))).symm
  simp_rw [hi, fun i ↦ lengthIndex_inf_eq_sum_finrank (hm i) (hf i) S,
    fun i ↦ lengthIndex_inf_eq_sum_finrank (hm' i) (hg i) S]

end Submodule
