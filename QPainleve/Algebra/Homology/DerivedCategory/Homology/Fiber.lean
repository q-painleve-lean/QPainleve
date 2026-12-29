/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-!
# Cohomology of the fibre of a map in one degree

For a distinguished triangle `U ⟶ X ⟶ Y ⟶ U⟦1⟧` with `X` and `Y` concentrated in degree
`d`, the fibre has the kernel in degree `d` and the cokernel in degree `d + 1`.
Each identification needs just one adjacent cohomology group to vanish.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (d : ℤ)

local notation "H" => homologyFunctor C

include hT

/-- The first arrow identifies the cohomology of the fibre with the kernel
when the target has no cohomology in the preceding degree. -/
def homologyObj₁IsoKernel (h₃ : IsZero ((H (d - 1)).obj T.obj₃)) :
    (H d).obj T.obj₁ ≅ kernel ((H d).map T.mor₂) := by
  have : Epi (((H 0).shift (d - 1)).map T.mor₂) := epi_of_target_iso_zero _ h₃.isoZero
  exact T.homologyIsoKernel (H 0) hT d

/-- The kernel inclusion recovers the first arrow on cohomology. -/
@[reassoc (attr := simp)]
theorem homologyObj₁IsoKernel_hom_ι (h₃ : IsZero ((H (d - 1)).obj T.obj₃)) :
    (homologyObj₁IsoKernel hT d h₃).hom ≫ kernel.ι ((H d).map T.mor₂) =
      (H d).map T.mor₁ := by
  unfold homologyObj₁IsoKernel
  erw [Triangle.homologyIsoKernel_hom, Triangle.homologyπ_kernel_ι]
  rfl

/-- The connecting map identifies the cokernel with the cohomology of the fibre
one degree higher when the source has no cohomology there. -/
def homologyObj₁IsoCokernel (h₂ : IsZero ((H d).obj T.obj₂)) :
    (H d).obj T.obj₁ ≅ cokernel ((H (d - 1)).map T.mor₂) := by
  have : Mono (((H 0).shift d).map T.mor₂) := mono_of_source_iso_zero _ h₂.isoZero
  exact T.homologyIsoCokernel (H 0) hT d

/-- The cokernel projection followed by the identification with fibre cohomology
is the connecting morphism. -/
@[reassoc (attr := simp)]
theorem π_homologyObj₁IsoCokernel_inv (h₂ : IsZero ((H d).obj T.obj₂)) :
    cokernel.π ((H (d - 1)).map T.mor₂) ≫ (homologyObj₁IsoCokernel hT d h₂).inv =
      HomologySequence.δ T (d - 1) d := by
  unfold homologyObj₁IsoCokernel
  erw [Triangle.homologyIsoCokernel_inv]
  exact T.cokernel_π_homologyι (H 0) hT d

/-- The fibre of a map of objects concentrated in degree `d` has no cohomology
outside degrees `d` and `d + 1`. -/
theorem isZero_homology_obj₁_of_ne
    (h₂ : ∀ i, i ≠ d → IsZero ((H i).obj T.obj₂))
    (h₃ : ∀ i, i ≠ d → IsZero ((H i).obj T.obj₃))
    (i : ℤ) (hi : i ≠ d) (hi' : i ≠ d + 1) :
    IsZero ((H i).obj T.obj₁) :=
  T.isZero_homology_obj₁ (H 0) hT i (h₃ (i - 1) (by omega)) (h₂ i hi)

end DerivedCategory
