/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # A pullback square from a kernel of a composite -/

public section

open CategoryTheory.Limits

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {A B D E Q : C}
    {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ E} {b : D ⟶ E}

/-- A commutative square over a mono is cartesian if the top edge
is a kernel of a composite whose second arrow kills the mono. -/
theorem of_isLimitKernelFork_comp (sq : CommSq t l r b) [Mono b]
    (q : E ⟶ Q) (w : b ≫ q = 0) {ht : t ≫ r ≫ q = 0}
    (h : IsLimit (KernelFork.ofι t ht)) : IsPullback t l r b := by
  have he (s : PullbackCone r b) : s.fst ≫ r ≫ q = 0 := by
    rw [← Category.assoc, s.condition, Category.assoc, w, comp_zero]
  let f (s : PullbackCone r b) := h.lift (KernelFork.ofι s.fst (he s))
  have hf (s : PullbackCone r b) : f s ≫ t = s.fst :=
    h.fac (KernelFork.ofι s.fst (he s)) WalkingParallelPair.zero
  have : Mono t := Fork.IsLimit.mono h
  refine IsPullback.of_isLimit' sq (PullbackCone.IsLimit.mk _ f hf ?_ ?_)
  · intro s
    change f s ≫ l = s.snd
    rw [← cancel_mono b, Category.assoc, ← sq.w, ← Category.assoc, hf, s.condition]
  · intro s m hm _
    exact (cancel_mono t).mp (hm.trans (hf s).symm)

end CategoryTheory.IsPullback
