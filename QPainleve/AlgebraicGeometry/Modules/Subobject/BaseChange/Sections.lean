/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.Algebra.Category.ModuleCat.Subobject

/-! # Images of quasi-coherent subobjects under affine base change -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R S : CommRingCat.{u}} {M N : (Spec R).Modules}
local notation "G" => moduleSpecΓFunctor (R := R)

/-- For a morphism between quasi-coherent modules on an affine scheme,
the sections of the image are precisely the range on sections. -/
theorem range_moduleSpecΓFunctor_imageSubobject_arrow [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) :
    LinearMap.range ((G).map (imageSubobject f).arrow).hom =
      LinearMap.range ((G).map f).hom := by
  have : (imageSubobject f : (Spec R).Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (imageSubobjectIso f).symm (isQuasicoherent_image f)
  have : Epi ((G).map (factorThruImageSubobject f)) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _)
  exact (ModuleCat.imageSubobject_eq_iff_range_eq _ _ _).mp
    ((G).imageSubobject_map_imageSubobject_arrow f)

/-- The range of the pulled back map is the image of the scalar extension
of the range. Quasi-coherence of the source suffices. -/
theorem map_range_moduleSpecΓPullback [M.IsQuasicoherent] (φ : R ⟶ S) (f : M ⟶ N) :
    let := φ.hom.toAlgebra
    ((LinearMap.range ((G).map f).hom).baseChange S).map ((φ.moduleSpecΓPullback.app N).hom) =
      LinearMap.range (moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map f)).hom := by
  intro alg
  have he := φ.moduleSpecΓPullback.naturality f
  simp only [Functor.comp_map] at he
  erw [← LinearMap.range_baseChange, ← LinearMap.range_comp]
  change LinearMap.range (((ModuleCat.extendScalars φ.hom).map ((G).map f) ≫
    φ.moduleSpecΓPullback.app N).hom) = _
  rw [he, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  rw [← φ.moduleSpecΓPullbackIso_hom]
  exact ModuleCat.range_eq_top_of_epi _

/-- After an arbitrary extension of scalars the step is recomputed as
an image. The original inclusion may lose injectivity. -/
theorem map_baseChange_eq_range_pulled [M.IsQuasicoherent] (φ : R ⟶ S)
    (U : Subobject M) [(U : (Spec R).Modules).IsQuasicoherent] :
    let := φ.hom.toAlgebra
    ((LinearMap.range ((G).map U.arrow).hom).baseChange S).map
      (φ.moduleSpecΓPullbackIso M).hom.hom =
        LinearMap.range (moduleSpecΓFunctor.map (pulled (Spec.map φ) U).arrow).hom := by
  intro alg
  rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, pulled_eq_imageSubobject]
  exact (map_range_moduleSpecΓPullback φ U.arrow).trans
    (range_moduleSpecΓFunctor_imageSubobject_arrow ((pullback (Spec.map φ)).map U.arrow)).symm

end AlgebraicGeometry.Scheme.Modules
