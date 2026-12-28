/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
public import QPainleve.CategoryTheory.Limits.PiKernel
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subobject.Limits

/-! # The change of simultaneous quotients along a family of inclusions -/

public noncomputable section

open CategoryTheory.Limits TauCeti

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}

section Single

variable {S T : Subobject M} (h : S ≤ T)

/-- Projection from the quotient by the smaller subobject onto the quotient by the larger. -/
def quotientProjection : cokernel S.arrow ⟶ cokernel T.arrow :=
  cokernel.map _ _ (ofLE S T h) (𝟙 M) (by simp)

@[reassoc (attr := simp)]
theorem π_quotientProjection :
    cokernel.π S.arrow ≫ quotientProjection h = cokernel.π T.arrow := by
  simp [quotientProjection]

instance : Epi (quotientProjection h) :=
  epi_of_epi_fac (π_quotientProjection h)

private theorem eq_ker (S : Subobject M) : S = kernelSubobject (cokernel.π S.arrow) := by
  rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory, mk_arrow]

/-- The kernel of the quotient projection is the interval subquotient. -/
def intervalKernelIso : cokernel (ofLE S T h) ≅ kernel (quotientProjection h) :=
  cokernelOfLEKernelSubobjectIso (cokernel.π S.arrow) (quotientProjection h)
    (eq_ker S) (by rw [π_quotientProjection]; exact eq_ker T) h

@[reassoc (attr := simp)]
theorem π_intervalKernelIso_hom_ι :
    cokernel.π (ofLE S T h) ≫ (intervalKernelIso h).hom ≫ kernel.ι (quotientProjection h) =
      T.arrow ≫ cokernel.π S.arrow := by
  rw [intervalKernelIso, π_cokernelOfLEKernelSubobjectIso_hom_ι]

end Single

variable {I : Type*} [HasProductsOfShape I C] {U V : I → Subobject M} (h : U ≤ V)

/-- Projection along the inclusions, simultaneously in every factor. -/
def quotientProductProjection :
    (∏ᶜ fun i ↦ cokernel (U i).arrow) ⟶ ∏ᶜ fun i ↦ cokernel (V i).arrow :=
  Limits.Pi.map fun i ↦ quotientProjection (h i)

@[reassoc (attr := simp)]
theorem quotientProductProjection_π (i : I) :
    quotientProductProjection h ≫ Pi.π _ i = Pi.π _ i ≫ quotientProjection (h i) := by
  rw [quotientProductProjection, Pi.map_π]

@[reassoc (attr := simp)]
theorem quotientDiagonal_projection :
    quotientDiagonal U ≫ quotientProductProjection h = quotientDiagonal V := by
  ext i
  simp

instance [Finite I] : Epi (quotientProductProjection h) := by
  rw [quotientProductProjection]
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact Pi.map_epi (fun i ↦ quotientProjection (h i))

include h in
/-- Surjectivity persists when all the subobjects are enlarged. -/
theorem epi_quotientDiagonal_of_le [Finite I] [Epi (quotientDiagonal U)] :
    Epi (quotientDiagonal V) := by
  rw [← quotientDiagonal_projection h]
  infer_instance

/-- Identify the product of interval subquotients with the kernel of the projection. -/
def intervalProductIso :
    (∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i))) ≅ kernel (quotientProductProjection h) :=
  Pi.mapIso (fun i ↦ intervalKernelIso (h i)) ≪≫ piKernelIso _

@[reassoc (attr := simp)]
theorem intervalProductIso_hom_ι_π (i : I) :
    (intervalProductIso h).hom ≫ kernel.ι _ ≫ Pi.π _ i =
      Pi.π _ i ≫ (intervalKernelIso (h i)).hom ≫ kernel.ι _ := by
  unfold intervalProductIso quotientProductProjection
  erw [Iso.trans_hom, Category.assoc, piKernelIso_hom_ι_assoc (fun i ↦ quotientProjection (h i)),
    Pi.map_π]
  change Limits.Pi.map (fun j ↦ (intervalKernelIso (h j)).hom) ≫ _ ≫ _ = _
  rw [Pi.map_π_assoc]

end CategoryTheory.Subobject
