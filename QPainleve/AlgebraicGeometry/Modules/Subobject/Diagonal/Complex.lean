/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.BaseChange
public import QPainleve.CategoryTheory.Subobject.Diagonal.Complex
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Bicartesian

/-! # Pullback of two-term diagonal complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject HomologicalComplex
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}

section

/-- Pulling the two-term diagonal complex back termwise agrees with recomputing
its terms and differential from the pullback images. -/
def pulledDiagonalComplexIso [Finite I] (U : I → Subobject M) (g : T ⟶ Y) :
    ((pullback g).mapHomologicalComplex (.up ℤ)).obj
        (double (quotientDiagonal U) ComplexShape.up_rel_zero_one) ≅
      double (quotientDiagonal (fun i ↦ pulled g (U i))) ComplexShape.up_rel_zero_one := by
  let F := pullback g
  refine (asIso (doubleToMapHomologicalComplex F (quotientDiagonal U)
    ComplexShape.up_rel_zero_one zero_ne_one)).symm ≪≫ ?_
  refine ?_ ≪≫ eqToIso (congrArg
    (fun V : I → Subobject (F.obj M) ↦ double (quotientDiagonal V) ComplexShape.up_rel_zero_one)
    (funext fun i ↦ (pulled_eq_imageSubobject g (U i)).symm))
  exact asIso (doubleMap ComplexShape.up_rel_zero_one zero_ne_one (𝟙 _)
    (F.mapQuotientProductIso U).hom ((Category.id_comp _).trans (F.map_quotientDiagonal U).symm))

/-- The pullback comparison uses the identity on the ambient module and
the canonical product of quotient comparisons on principal parts. -/
@[reassoc (attr := simp)]
theorem doubleToMapHomologicalComplex_pulledDiagonalComplexIso_hom [Finite I]
    (U : I → Subobject M) (g : T ⟶ Y) :
    doubleToMapHomologicalComplex (pullback g) (quotientDiagonal U)
        ComplexShape.up_rel_zero_one zero_ne_one ≫ (pulledDiagonalComplexIso U g).hom =
      doubleMap ComplexShape.up_rel_zero_one zero_ne_one (𝟙 _)
          ((pullback g).mapQuotientProductIso U).hom
          ((Category.id_comp _).trans ((pullback g).map_quotientDiagonal U).symm) ≫
        eqToHom (congrArg (fun V : I → Subobject ((pullback g).obj M) ↦
          double (quotientDiagonal V) ComplexShape.up_rel_zero_one)
          (funext fun i ↦ (pulled_eq_imageSubobject g (U i)).symm)) := by
  simp [pulledDiagonalComplexIso]

variable [HasProductsOfShape I Y.Modules] {U V : I → Subobject M} (h : U ≤ V)
    [Epi (quotientDiagonal V)]

/-- The interval comparison survives pullback whenever the intersection
at the auxiliary cut still embeds into the ambient module. -/
theorem quasiIso_map_intervalToDiagonal_of_mono (g : T ⟶ Y)
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow)) :
    QuasiIso (((pullback g).mapHomologicalComplex (.up ℤ)).map (intervalToDiagonal h)) := by
  rw [intervalToDiagonal_def]
  apply quasiIso_map_doubleMap_of_bicartesianSq
  apply (TauCeti.ExactStructure.abelian _).bicartesianSq_of_isPushout_of_isInflation
  · exact (TauCeti.ExactStructure.abelian_isInflation_iff _).mpr hm
  · have : Epi (quotientProductProjection h) := epi_of_epi_fac (quotientDiagonal_projection h)
    exact (pullback g).map_isPushout ((isPushout_quotientDiagonal_iff h).mpr inferInstance)

/-- After any pullback, the inclusion of the interval complex into the
diagonal complex remains a quasi-isomorphism if the principal parts at
the auxiliary cut are flat at the image points. -/
theorem quasiIso_map_intervalToDiagonal (g : T ⟶ Y)
    (hf : ∀ x : T, Module.Flat (Y.presheaf.stalk (g x))
      ((∏ᶜ fun i ↦ cokernel (V i).arrow).presheaf.stalk (g x))) :
    QuasiIso (((pullback g).mapHomologicalComplex (.up ℤ)).map (intervalToDiagonal h)) := by
  apply quasiIso_map_intervalToDiagonal_of_mono
  rw [← kernelSubobject_quotientDiagonal]
  exact mono_pullback_kernelSubobject_of_flat _ g hf

end

end AlgebraicGeometry.Scheme.Modules
