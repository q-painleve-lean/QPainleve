/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Quotient.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # The kernel of a quotient projection as an interval -/

public noncomputable section

open CategoryTheory.Limits TauCeti

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {S T : Subobject M} (h : S ≤ T)

/-- The kernel of the quotient projection is the interval subquotient. -/
def intervalKernelIso : cokernel (ofLE S T h) ≅ kernel (quotientProjection h) :=
  cokernelOfLEKernelSubobjectIso (cokernel.π S.arrow) (quotientProjection h)
    (by simp) (by simp) h

@[reassoc (attr := simp)]
theorem π_intervalKernelIso_hom_ι :
    cokernel.π (ofLE S T h) ≫ (intervalKernelIso h).hom ≫ kernel.ι (quotientProjection h) =
      T.arrow ≫ cokernel.π S.arrow := by
  rw [intervalKernelIso, π_cokernelOfLEKernelSubobjectIso_hom_ι]

end CategoryTheory.Subobject
