/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic

import Mathlib.Order.Interval.Set.Fin

/-!
# Finite sets of indices in an appended tuple

A subset with no indices in the first block is the shifted preimage determined
by its membership test on the second block.
-/

public section

namespace Finset

/-- If the head indices are absent, a finite subset is the shifted image of the
indices satisfying its tail membership predicate. -/
theorem eq_map_natAddEmb_of_mem {k m : ℕ} (t : Finset (Fin (k + m)))
    (p : Fin m → Prop) [DecidablePred p] (hhead : ∀ a : Fin k, a.castAdd m ∉ t)
    (htail : ∀ a : Fin m, a.natAdd k ∈ t ↔ p a) :
    t = (Finset.univ.filter p).map (Fin.natAddEmb k) := by
  ext l
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) l
  · rw [Finset.mem_map]
    refine iff_of_false (hhead a) ?_
    rintro ⟨b, _, hab⟩
    have hr : a.castAdd m ∈ Set.range (Fin.natAdd k : Fin m → Fin (k + m)) := ⟨b, hab⟩
    rw [Fin.range_natAdd] at hr
    exact a.isLt.not_ge hr
  · rw [← Fin.natAddEmb_apply, Finset.mem_map']
    simpa only [Fin.natAddEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and] using htail a

end Finset
