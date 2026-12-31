/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-! # Saturation of the kernel in a sequence of vector bundles -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {A E B : FiniteLocallyFreeSheaf X}
    {f : A ⟶ E} {g : E ⟶ B} {w : f.hom ≫ g.hom = 0}

/-- The image of the first map in an exact sequence of bundles
is the saturation of its generic image, without normality or dimension
assumptions on the base. -/
theorem affineRange_eq_saturatedSubsheaf_of_exact
    (h : (ShortComplex.mk f.hom g.hom w).Exact) :
    f.hom.affineRange = E.saturatedSubsheaf (LinearMap.range ((genericFiber X).map f).hom.hom) := by
  refine Scheme.Modules.AffineSubmoduleData.ext (funext fun U ↦ ?_)
  rcases isEmpty_or_nonempty (U : X.Opens) with hU | hU
  · exact Subsingleton.elim _ _
  ext s
  rw [Scheme.Modules.Hom.mem_affineRange_submodule_iff, mem_submodule_saturatedSubsheaf_iff,
    range_genericFiber_map_eq_ker _ _ h, LinearMap.mem_ker]
  change (∃ t, f.hom.app U t = s) ↔
    ((genericFiber X).map g).hom (E.sectionsToGenericFiber U s) = 0
  rw [← sectionsToGenericFiber_naturality g, map_eq_zero_iff _
    (B.sectionsToGenericFiber_injective U)]
  exact (Scheme.Modules.exact_app_of_isAffineOpen h U U.property s).symm

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
