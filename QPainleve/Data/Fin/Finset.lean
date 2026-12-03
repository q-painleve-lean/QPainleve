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
      have h : s.map finSumFinEquiv.symm.toEmbedding = u.disjSum v := by
        apply Finset.eq_disjSum_iff.mpr
        constructor
        · ext a
          simpa only [Finset.mem_toLeft, Finset.mem_map_equiv, Equiv.symm_symm,
            finSumFinEquiv_apply_left] using hleft a
        · ext b
          simpa only [Finset.mem_toRight, Finset.mem_map_equiv, Equiv.symm_symm,
            finSumFinEquiv_apply_right] using hright b
      simpa only [Finset.map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
        Finset.map_refl] using
        congrArg (Finset.map finSumFinEquiv.toEmbedding) h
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
