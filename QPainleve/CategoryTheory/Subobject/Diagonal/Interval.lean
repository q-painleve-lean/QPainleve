/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic
public import QPainleve.CategoryTheory.Subobject.Quotient.Interval
public import QPainleve.CategoryTheory.Limits.PiKernel

/-! # The change of simultaneous quotients along a family of inclusions -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}

variable {I : Type*} [HasProductsOfShape I C] {U V : I → Subobject M} (h : U ≤ V)

/-- Projection along the inclusions, simultaneously in every factor. -/
def quotientProductProjection :
    (∏ᶜ fun i ↦ cokernel (U i).arrow) ⟶ ∏ᶜ fun i ↦ cokernel (V i).arrow :=
  Limits.Pi.map fun i ↦ quotientProjection (h i)

theorem quotientProductProjection_def :
    quotientProductProjection h = Limits.Pi.map (fun i ↦ quotientProjection (h i)) := by rfl

@[reassoc (attr := simp)]
theorem quotientProductProjection_π (i : I) :
    quotientProductProjection h ≫ Pi.π _ i = Pi.π _ i ≫ quotientProjection (h i) := by
  rw [quotientProductProjection, Pi.map_π]

@[simp] theorem quotientProductProjection_refl (U : I → Subobject M) :
    quotientProductProjection (le_refl U) = 𝟙 _ := by
  simp [quotientProductProjection_def]

@[reassoc (attr := simp)]
theorem quotientProductProjection_comp {W : I → Subobject M} (h' : V ≤ W) :
    quotientProductProjection h ≫ quotientProductProjection h' =
      quotientProductProjection (h.trans h') := by
  simp [quotientProductProjection_def, Limits.Pi.map_comp_map]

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
