/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Detection
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.GlobalSections.Basic
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.GlobalSections.Excision
import QPainleve.AlgebraicGeometry.Modules.Restriction.Unit
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections.OpenImmersion

/-! # Recognition of graph lines by derived global sections -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable {K : DerivedCategory X.Modules}

/-- For complexes with quasi-coherent cohomology on an affine scheme,
the derived sections being a line in degree zero detect the graph-line condition. -/
theorem derivedGraphLineProperty_iff_singleDegreeProperty_of_isAffine [IsAffine X]
    (hK : DQCoh X K) :
    (X ↘ Spec (.of R)).derivedGraphLineProperty K ↔
      singleDegreeProperty R 0 1 ((derivedGlobalSections R X).obj K) := by
  refine ⟨singleDegreeProperty_derivedGlobalSections_of_derivedGraphLineProperty R, fun h ↦ ?_⟩
  rw [singleDegreeProperty_iff_homology, TauCeti.CommAlgCat.finiteProjectiveOfRank_one_iff] at h
  have hz (i : ℤ) (hi : i ≠ 0) :=
    isZero_homology_of_isZero_homology_derivedGlobalSections R hK i (h.1 i hi)
  have : ((homologyFunctor X.Modules 0).obj K).IsQuasicoherent := DQCoh.mem_iff.mp hK 0
  have : K.IsGE 0 := (isGE_iff _ _).mpr fun i hi ↦ hz i hi.ne
  have : K.IsLE 0 := (isLE_iff _ _).mpr fun i hi ↦ hz i hi.ne'
  let a := (derivedGlobalSections R X).mapIso (isoSingleFunctorHomology K 0) ≪≫
    derivedGlobalSectionsSingleIsoOfIsAffine R ((homologyFunctor X.Modules 0).obj K) 0
  let e := (homologyFunctor (ModuleCat R) 0).mapIso a ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _
  have : Module.Invertible R ((homologyFunctor (ModuleCat R) 0).obj
      ((derivedGlobalSections R X).obj K)) := h.2
  rw [Scheme.Hom.derivedGraphLineProperty_iff, graphLineProperty_iff_invertible_globalSections]
  exact ⟨inferInstance, inferInstance, Module.Invertible.congr e.toLinearEquiv⟩

universe z

variable {U V : X.Opens} [HasDerivedCategory.{z} U.toScheme.Modules]
    [HasDerivedCategory.{z} V.toScheme.Modules] (hUV : U ⊔ V = ⊤)
    (hU : IsZero (U.ι.derivedRestrict.obj K))

include hUV hU

/-- Excision for derived global sections when the complement misses the support. -/
theorem isIso_derivedGlobalSectionsRestrict_app_of_isZero :
    IsIso ((V.ι.derivedGlobalSectionsRestrict R).app K) := by
  have := Scheme.isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hU
  rw [Scheme.Hom.derivedGlobalSectionsRestrict_app]
  infer_instance

/-- It suffices to have quasi-coherent cohomology on an affine open
containing the support to test for a graph line by derived global sections. -/
theorem derivedGraphLineProperty_iff_singleDegreeProperty_of_isZero_restrict
    [IsAffine V.toScheme] (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K)) :
    (X ↘ Spec (.of R)).derivedGraphLineProperty K ↔
      singleDegreeProperty R 0 1 ((derivedGlobalSections R X).obj K) := by
  have := isIso_derivedGlobalSectionsRestrict_app_of_isZero R hUV hU
  let e := asIso ((V.ι.derivedGlobalSectionsRestrict R).app K)
  rw [Scheme.Hom.derivedGraphLineProperty_iff_of_isZero_restrict _ hUV hU hV,
    (singleDegreeProperty R 0 1).prop_iff_of_iso e]
  exact derivedGraphLineProperty_iff_singleDegreeProperty_of_isAffine R hV

end AlgebraicGeometry.Scheme.Modules
