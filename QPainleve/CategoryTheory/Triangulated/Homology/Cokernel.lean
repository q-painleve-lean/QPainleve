/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-! # Cokernels in consecutive degrees of a homology sequence -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {D A : Type*} [Category* D] [Category* A] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Pretriangulated D] [Abelian A]
    (T : Triangle D) (F : D ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
    (hT : T ∈ distTriang D) (i j : ℤ) (hij : i + 1 = j)
    [Mono ((F.shift j).map T.mor₂)]

/-- Identify the first term in degree j with the cokernel in the preceding degree i. -/
def homologyIsoCokernelAt :
    (F.shift j).obj T.obj₁ ≅ cokernel ((F.shift i).map T.mor₂) := by
  obtain rfl : i = j - 1 := by omega
  exact T.homologyIsoCokernel F hT j

@[reassoc (attr := simp)]
theorem π_homologyIsoCokernelAt_inv :
    cokernel.π _ ≫ (T.homologyIsoCokernelAt F hT i j hij).inv =
      F.homologySequenceδ T i j hij := by
  obtain rfl : i = j - 1 := by omega
  simp only [homologyIsoCokernelAt, homologyIsoCokernel_inv]
  exact T.cokernel_π_homologyι F hT j

end CategoryTheory.Pretriangulated.Triangle
