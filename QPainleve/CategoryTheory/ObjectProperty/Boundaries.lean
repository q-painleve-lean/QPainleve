/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Homology

/-! # Object properties of the boundaries of a complex -/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}
    (P : ObjectProperty C) [P.IsClosedUnderKernels]

/-- Closure under kernels gives the cycles from two consecutive terms. -/
theorem prop_cycles_of_prop_X_next (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h : P (K.X i)) (hn : P (K.X (c.next i))) : P (K.cycles i) :=
  P.prop_of_isLimit_kernelFork (K.cyclesIsKernel i _ rfl) h hn

/-- For a property closed under kernels and cokernels, three consecutive
terms suffice to control the middle boundaries. -/
theorem prop_boundaries_of_prop_X_prev_X_next [P.IsClosedUnderCokernels]
    (K : HomologicalComplex C c) (i : ι) [K.HasHomology i] [HasKernel (K.homologyπ i)]
    (hp : P (K.X (c.prev i))) (h : P (K.X i)) (hn : P (K.X (c.next i))) :
    P (kernel (K.homologyπ i)) :=
  P.prop_kernel _ (P.prop_cycles_of_prop_X_next K i h hn)
    (P.prop_homology_of_prop_X_prev_X_next K i hp h hn)

end CategoryTheory.ObjectProperty
