/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic

/-!
# Finite sets of indices in an appended tuple

A subset with no indices in the first block is the shifted preimage determined
by its membership test on the second block.
-/

public section

namespace Finset

/-- If the head indices are absent and tail membership is detected by `f`, the
set is the image under `Fin.natAddEmb` of the selected tail indices. -/
theorem eq_map_natAddEmb_of_mem {k m n : ℕ} (t : Finset (Fin (k + m))) (s : Finset (Fin n))
    (f : Fin m → Fin n) (hhead : ∀ a : Fin k, a.castAdd m ∉ t)
    (htail : ∀ a : Fin m, a.natAdd k ∈ t ↔ f a ∈ s) :
    t = (Finset.univ.filter fun l ↦ f l ∈ s).map (Fin.natAddEmb k) := by
  ext l
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) l
  · rw [Finset.mem_map]
    refine iff_of_false (hhead a) ?_
    rintro ⟨b, _, hab⟩
    have he := congrArg Fin.val hab
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at he
    omega
  · rw [← Fin.natAddEmb_apply, Finset.mem_map']
    simpa only [Fin.natAddEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and] using htail a

end Finset
