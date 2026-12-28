/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # Restriction to a kernel when the composite is epic -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)

local notation "r" => kernel.map (f ≫ g) g f (𝟙 _) (by simp)

/-- Restricting to the kernel of the composite gives an exact sequence ending
in the original cokernel. -/
theorem kernelMap_kernelι_cokernelπ_exact :
    (ShortComplex.mk (r) (kernel.ι g ≫ cokernel.π f) (by simp)).Exact := by
  have he := kernelCokernelCompSequence_exact f g
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (S₁ := (kernelCokernelCompSequence f g).sc he.toIsComplex 1)
    (Iso.refl _) (Iso.refl _) { hom := -𝟙 _, inv := -𝟙 _ } ?_ ?_) (he.exact 1)
  · simp
  · dsimp
    rw [kernelCokernelCompSequence.δ_fac]
    simp

variable [Epi (f ≫ g)]

/-- The kernel of the second map surjects onto the cokernel of the first
when the composite is epic. -/
theorem epi_kernelι_comp_cokernelπ : Epi (kernel.ι g ≫ cokernel.π f) := by
  have : Epi (image.ι f ≫ g) :=
    epi_of_epi_fac (show factorThruImage f ≫ image.ι f ≫ g = f ≫ g by simp)
  have he : Epi (kernel.ι g ≫ cokernel.π (image.ι f)) :=
    (TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi (image.ι f) g).epi_g
  have hπ : cokernel.π (image.ι f) ≫ (cokernelImageι f).hom = cokernel.π f := by
    simp [cokernelImageι]
  rw [← hπ, ← Category.assoc]
  infer_instance

/-- For an epic composite, the original cokernel is universal for the restricted map. -/
def isColimitCokernelCoforkKernelMap :
    IsColimit (CokernelCofork.ofπ (kernel.ι g ≫ cokernel.π f)
      (show (r) ≫ kernel.ι g ≫ cokernel.π f = 0 by simp)) :=
  letI : Epi (kernel.ι g ≫ cokernel.π f) := epi_kernelι_comp_cokernelπ f g
  (kernelMap_kernelι_cokernelπ_exact f g).gIsCokernel

/-- If the composite is epic then restricting the first map to the preimage
of the second kernel does not change its cokernel. -/
def cokernelKernelMapIso : cokernel (r) ≅ cokernel f :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (isColimitCokernelCoforkKernelMap f g)

@[reassoc (attr := simp)]
theorem π_cokernelKernelMapIso_hom :
    cokernel.π (r) ≫ (cokernelKernelMapIso f g).hom = kernel.ι g ≫ cokernel.π f :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom
    (isColimitCokernelCoforkKernelMap f g) WalkingParallelPair.one

end CategoryTheory
