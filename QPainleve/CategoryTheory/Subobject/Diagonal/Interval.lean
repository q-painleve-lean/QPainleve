/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic
public import QPainleve.CategoryTheory.Subobject.Image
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

/-- The interval target is the kernel of projection onto the larger subobjects'
quotient product. -/
def intervalProductIsKernel :
    IsLimit (KernelFork.ofι ((intervalProductIso h).hom ≫ kernel.ι (quotientProductProjection h))
    (show _ ≫ quotientProductProjection h = 0 by simp)) :=
  kernel.isoKernel _ _ (intervalProductIso h) rfl

end CategoryTheory.Subobject

namespace CategoryTheory.Functor

open CategoryTheory.Subobject

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {M : C} {I : Type*} [HasProductsOfShape I C] [HasProductsOfShape I D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]

local notation "img" U:arg =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map F (Subobject.arrow (U i)))

variable {U U' : I → Subobject M} (u : U ≤ U')
    [∀ i, PreservesColimit (parallelPair (U i).arrow 0) F]
    [∀ i, PreservesColimit (parallelPair (U' i).arrow 0) F]
    [PreservesLimit (Discrete.functor fun i ↦ cokernel (U i).arrow) F]
    [PreservesLimit (Discrete.functor fun i ↦ cokernel (U' i).arrow) F]

local notation "p" =>
  ((fun i ↦ Functor.monotone_imageSubobject_map_arrow F M (u i)) : (img U) ≤ (img U'))

/-- Transition on the product of principal parts under preservation of its presentations. -/
@[reassoc (attr := simp)]
theorem map_quotientProductProjection :
    F.map (quotientProductProjection u) ≫ (F.mapQuotientProductIso U').hom =
      (F.mapQuotientProductIso U).hom ≫ quotientProductProjection (p) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, mapQuotientProductIso_hom_π, ← Category.assoc, ← map_comp,
    quotientProductProjection_π, map_comp, Category.assoc, Category.assoc,
    quotientProductProjection_π, mapQuotientProductIso_hom_π_assoc]
  congr 1
  have he : Epi (F.map (cokernel.π (U i).arrow)) :=
    Cofork.IsColimit.epi (isColimitOfHasCokernelOfPreservesColimit F (U i).arrow)
  rw [← cancel_epi (F.map (cokernel.π (U i).arrow)), ← Category.assoc, ← map_comp]
  simp

end CategoryTheory.Functor
