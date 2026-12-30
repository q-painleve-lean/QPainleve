/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Realization
public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Projective
import TauCeti.Algebra.Homology.Split

/-! # Equivalence with graded objects when all objects are projective -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open HomologicalComplex in
/-- Splittings of the inclusions of cycles suffice to realize a complex by a graded object. -/
theorem mem_essImage_ofGradedObject_of_isSplitMono_iCycles (K : CochainComplex C ℤ)
    [∀ i, IsSplitMono (K.iCycles i)] :
    (ofGradedObject C).essImage (Q.obj K) := by
  let X : GradedObject ℤ C := fun i ↦ K.homology i
  let e : (HomologicalComplex.ofGradedObject C (.up ℤ)).obj X ≅ K.homologyComplex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ eqToIso (ofGradedObject_obj_X (.up ℤ) X i)) (by simp [homologyComplex])
  have := (isIso_Q_map_iff_quasiIso _ K.toHomologyComplex).2
    ⟨fun i ↦ by rw [quasiIsoAt_iff_isIso_homologyMap]; infer_instance⟩
  exact ⟨X, ⟨Q.mapIso e ≪≫ (asIso (Q.map K.toHomologyComplex)).symm⟩⟩

/-- If all objects are projective, there are no additional derived maps between
complexes with zero differential, and all complexes are formal. -/
theorem isEquivalence_ofGradedObject_of_forall_projective
    (h : ∀ X : C, Projective X) : (ofGradedObject C).IsEquivalence := by
  have := isEquivalence_Qh_of_forall_projective h
  have : (Q (C := C)).Full := Functor.Full.of_iso (quotientCompQhIso C)
  refine { essSurj := ⟨fun K ↦ ?_⟩ }
  let L := Q.objPreimage K
  have (i : ℤ) : IsSplitMono (L.iCycles i) := by
    have := h (cokernel (L.iCycles i))
    infer_instance
  exact (ofGradedObject C).essImage.prop_of_iso (Q.objObjPreimageIso K)
    (mem_essImage_ofGradedObject_of_isSplitMono_iCycles C L)

/-- Graded cohomology classifies objects and morphisms of the unbounded derived category. -/
theorem isEquivalence_gradedHomologyFunctor_of_forall_projective
    (h : ∀ X : C, Projective X) : (gradedHomologyFunctor C).IsEquivalence := by
  have := isEquivalence_ofGradedObject_of_forall_projective C h
  exact Functor.isEquivalence_of_comp_left (ofGradedObject C) _

end DerivedCategory
