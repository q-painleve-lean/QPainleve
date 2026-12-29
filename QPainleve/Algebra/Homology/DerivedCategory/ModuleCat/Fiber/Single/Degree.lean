/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.Algebra.Homology.DerivedCategory.Single.Fiber

/-! # The single-degree criterion for the fibre of a module map -/

public noncomputable section

open TauCeti CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u w

namespace DerivedCategory

section

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {A B : ModuleCat.{u} R} (u : A ⟶ B) (d : ℤ)
    {U : DerivedCategory (ModuleCat.{u} R)} {f : U ⟶ (singleFunctor _ d).obj A}
    {δ : (singleFunctor _ d).obj B ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f ((singleFunctor _ d).map u) δ ∈ distTriang _)

/-- Cohomology in degree `d` identifies canonically with the linear kernel. -/
def homologyFiberSingleFunctorMapIsoKer :
    (homologyFunctor _ d).obj U ≅ ModuleCat.of R (LinearMap.ker u.hom) :=
  homologyFiberSingleFunctorMapIsoKernel u d hT ≪≫ ModuleCat.kernelIsoKer u

/-- Composing the comparison with the linear inclusion gives the map from the fibre. -/
@[reassoc (attr := simp)]
theorem homologyFiberSingleFunctorMapIsoKer_hom_subtype :
    (homologyFiberSingleFunctorMapIsoKer u d hT).hom ≫ ModuleCat.ofHom u.hom.ker.subtype =
      (homologyFunctor _ d).map f ≫ (singleFunctorCompHomologyFunctorIso _ d).hom.app A := by
  simp [homologyFiberSingleFunctorMapIsoKer]

end

section

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {A B : ModuleCat.{u} R} (u : A ⟶ B) (d : ℤ)
    {U : DerivedCategory (ModuleCat.{u} R)} {f : U ⟶ (singleFunctor _ d).obj A}
    {δ : (singleFunctor _ d).obj B ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f ((singleFunctor _ d).map u) δ ∈ distTriang _)

include hT in
/-- A fibre is finite projective of rank `r` in degree `d` exactly when the original
linear map is surjective with finite projective kernel of rank `r`. -/
theorem singleDegreeProperty_fiber_singleFunctor_map_iff (r : ℕ) :
    singleDegreeProperty R d r U ↔ Function.Surjective u.hom ∧
      (CommAlgCat.finiteProjectiveOfRank R r).prop
        (LocallyDiscrete.mk (Opposite.op (Opposite.op (CommAlgCat.of R R))))
        (ModuleCat.of R (LinearMap.ker u.hom)) := by
  rw [singleDegreeProperty_iff_homology, isZero_homology_fiber_singleFunctor_map_iff u d hT,
    ModuleCat.epi_iff_surjective]
  exact and_congr_right fun _ ↦ ObjectProperty.prop_iff_of_iso _
    (homologyFiberSingleFunctorMapIsoKer u d hT)

end

end DerivedCategory
