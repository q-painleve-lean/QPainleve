/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Epimorphisms and cokernels on an affine scheme -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {M N : (Spec R).Modules} (f : M ⟶ N)
local notation "G" => moduleSpecΓFunctor (R := R)

/-- If the target is quasi-coherent then surjectivity on global
sections implies epimorphy, with no restriction on the source. -/
theorem epi_of_epi_moduleSpecΓFunctor_map [N.IsQuasicoherent] [Epi ((G).map f)] :
    Epi f := by
  have : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp inferInstance
  have e : (tilde.functor R).map ((G).map f) ≫ N.fromTildeΓ = M.fromTildeΓ ≫ f :=
    fromTildeΓNatTrans.naturality f
  have htilde : Epi ((tilde.functor R).map ((G).map f)) := (tilde.functor R).map_epi _
  have hπ : Epi N.fromTildeΓ := inferInstance
  have : Epi (M.fromTildeΓ ≫ f) := by
    rw [← e]
    exact @epi_comp _ _ _ _ _ _ htilde _ hπ
  exact epi_of_epi M.fromTildeΓ f

/-- Global sections preserve the cokernel of any morphism of
quasi-coherent modules on an affine scheme. -/
theorem preservesCokernel_moduleSpecΓFunctor [M.IsQuasicoherent] [N.IsQuasicoherent] :
    PreservesColimit (parallelPair f 0) G := by
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  apply (CokernelCofork.isColimitMapCoconeEquiv _ G).invFun
  have : Epi ((ShortComplex.mk f _ (cokernel.condition f)).map G).g :=
    (ModuleCat.epi_iff_surjective _).mpr
      (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _)
  exact (exact_map_moduleSpecΓFunctor_of_isQuasicoherent
    (ShortComplex.exact_cokernel f)).gIsCokernel

end AlgebraicGeometry.Scheme.Modules
