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

/-- If the head indices are absent and tail membership is detected by `f`, the
set is the image under `Fin.natAddEmb` of the selected tail indices. -/
theorem eq_map_natAddEmb_of_mem {α : Type*} [DecidableEq α] {k m : ℕ}
    (t : Finset (Fin (k + m))) (s : Finset α)
    (f : Fin m → α) (hhead : ∀ a : Fin k, a.castAdd m ∉ t)
    (htail : ∀ a : Fin m, a.natAdd k ∈ t ↔ f a ∈ s) :
    t = (Finset.univ.filter fun l ↦ f l ∈ s).map (Fin.natAddEmb k) := by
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
