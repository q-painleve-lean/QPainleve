/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Homology.ShortComplex.Exact

/-! # Exactness of the kernel subobject sequence -/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

/-- The arrow of the kernel subobject gives an exact pair with the original morphism. -/
theorem exact_kernelSubobject_arrow (p : X ⟶ Y) :
    (ShortComplex.mk (kernelSubobject p).arrow p (kernelSubobject_arrow_comp p)).Exact := by
  rw [ShortComplex.exact_iff_image_eq_kernel]
  change imageSubobject (kernelSubobject p).arrow = kernelSubobject p
  rw [imageSubobject_mono, Subobject.mk_arrow]

/-- Postcomposition preserves the kernel of an epimorphism precisely
when the second morphism is monic. -/
theorem kernelSubobject_comp_eq_iff_of_epi (p : X ⟶ Y) [Epi p] (i : Y ⟶ Z) :
    kernelSubobject (p ≫ i) = kernelSubobject p ↔ Mono i := by
  refine ⟨fun h ↦ ?_, fun _ ↦ kernelSubobject_comp_mono _ _⟩
  let S := ShortComplex.mk (kernelSubobject p).arrow p (kernelSubobject_arrow_comp p)
  have hS : S.Exact := exact_kernelSubobject_arrow p
  have : Epi S.g := show Epi p by infer_instance
  apply hS.mono_of_exact_comp i (by rw [← Category.assoc, S.zero, zero_comp])
  rw [ShortComplex.exact_iff_image_eq_kernel]
  change imageSubobject (kernelSubobject p).arrow = kernelSubobject (p ≫ i)
  rw [imageSubobject_mono, Subobject.mk_arrow, h]

/-- Factoring a map through its image leaves its kernel subobject unchanged. -/
@[simp] theorem kernelSubobject_abelian_factorThruImage (a : X ⟶ Y) :
    kernelSubobject (Abelian.factorThruImage a) = kernelSubobject a := by
  simpa only [Abelian.image.fac] using
    (kernelSubobject_comp_mono (Abelian.factorThruImage a) (Abelian.image.ι a)).symm

end CategoryTheory.Limits
