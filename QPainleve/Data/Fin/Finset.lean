/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite sets of indices in an appended tuple

A subset with no indices in the first block is the shifted preimage determined
by its membership test on the second block.
-/

public section

namespace Finset

/-- A finite subset of a sum of ordinal intervals is determined by its members in
the two blocks. -/
theorem eq_map_castAddEmb_union_map_natAddEmb_of_mem {m n : ℕ} (s : Finset (Fin (m + n)))
    (u : Finset (Fin m)) (v : Finset (Fin n))
    (hleft : ∀ a : Fin m, a.castAdd n ∈ s ↔ a ∈ u)
    (hright : ∀ b : Fin n, b.natAdd m ∈ s ↔ b ∈ v) :
    s = u.map (Fin.castAddEmb n) ∪ v.map (Fin.natAddEmb m) := by
  calc
    s = (u.disjSum v).map finSumFinEquiv.toEmbedding := by
      ext i
      rw [Finset.mem_map_equiv]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simpa only [finSumFinEquiv_symm_apply_castAdd, Finset.inl_mem_disjSum] using hleft a
      · simpa only [finSumFinEquiv_symm_apply_natAdd, Finset.inr_mem_disjSum] using hright b
    _ = _ := by
      rw [Finset.map_disjSum, Finset.disjUnion_eq_union]
      rfl

/-- If the head indices are absent, a finite subset is the shifted image of the
indices satisfying its tail membership predicate. -/
theorem eq_map_natAddEmb_of_mem {k m : ℕ} (t : Finset (Fin (k + m)))
    (p : Fin m → Prop) [DecidablePred p] (hhead : ∀ a : Fin k, a.castAdd m ∉ t)
    (htail : ∀ a : Fin m, a.natAdd k ∈ t ↔ p a) :
    t = (Finset.univ.filter p).map (Fin.natAddEmb k) := by
  simpa only [Finset.map_empty, Finset.empty_union] using
    t.eq_map_castAddEmb_union_map_natAddEmb_of_mem ∅ (Finset.univ.filter p)
      (fun a ↦ by simp [hhead a]) (fun a ↦ by simpa using htail a)

end Finset
