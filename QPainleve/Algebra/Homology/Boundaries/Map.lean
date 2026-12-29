/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.Boundaries

/-! # Boundaries under a homology-preserving functor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
    [HasKernels C] [HasKernels D] {c : ComplexShape ι}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (K : HomologicalComplex C c) (i : ι) [PreservesLimit (parallelPair (K.homologyπ i) 0) F]

/-- Comparison on boundaries, obtained by taking the kernel of the class map. -/
def mapBoundariesIso :
    Limits.kernel (((F.mapHomologicalComplex c).obj K).homologyπ i) ≅
      F.obj (Limits.kernel (K.homologyπ i)) :=
  kernel.mapIso _ _ ((K.sc i).mapCyclesIso F)
    ((F.mapHomologicalComplexCompHomologyFunctorIso c i).app K)
    (F.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app c i K) ≪≫
      (PreservesKernel.iso F (K.homologyπ i)).symm

/-- Compatibility with the inclusion into the cycles. -/
@[reassoc, simp]
lemma mapBoundariesIso_hom_map_ι :
    (F.mapBoundariesIso K i).hom ≫ F.map (kernel.ι (K.homologyπ i)) =
      kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
        ((K.sc i).mapCyclesIso F).hom := by
  simp [mapBoundariesIso]

/-- The inverse comparison also respects the inclusion into cycles. -/
@[reassoc, simp]
lemma mapBoundariesIso_inv_ι :
    (F.mapBoundariesIso K i).inv ≫ kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) =
      F.map (kernel.ι (K.homologyπ i)) ≫ ((K.sc i).mapCyclesIso F).inv := by
  rw [Iso.inv_comp_eq, F.mapBoundariesIso_hom_map_ι_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Compatibility of the inverse with the differential onto boundaries. -/
@[reassoc, simp]
lemma map_toBoundaries_mapBoundariesIso_inv (j : ι) :
    F.map (K.toBoundaries j i) ≫ (F.mapBoundariesIso K i).inv =
      ((F.mapHomologicalComplex c).obj K).toBoundaries j i := by
  apply (cancel_mono (kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i))).mp
  rw [Category.assoc, mapBoundariesIso_inv_ι, ← Category.assoc, ← F.map_comp,
    K.toBoundaries_ι, HomologicalComplex.toBoundaries_ι]
  apply (cancel_mono (((F.mapHomologicalComplex c).obj K).iCycles i)).mp
  have he : ((K.sc i).mapCyclesIso F).inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) := by
    rw [Iso.inv_comp_eq]
    exact ((K.sc i).mapCyclesIso_hom_iCycles F).symm
  rw [Category.assoc, he, HomologicalComplex.toCycles_i, ← F.map_comp,
    HomologicalComplex.toCycles_i]
  rfl

/-- The factorization of the differential through boundaries is preserved. -/
@[reassoc, simp]
lemma toBoundaries_mapBoundariesIso_hom (j : ι) :
    ((F.mapHomologicalComplex c).obj K).toBoundaries j i ≫
      (F.mapBoundariesIso K i).hom = F.map (K.toBoundaries j i) := by
  symm
  rw [← Iso.comp_inv_eq, map_toBoundaries_mapBoundariesIso_inv]

end CategoryTheory.Functor
