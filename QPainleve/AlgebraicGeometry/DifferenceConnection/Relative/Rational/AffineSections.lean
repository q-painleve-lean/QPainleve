/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Affine.Sections
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.OpenSections

/-! # The rational shift on sections of an affine pole complement -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open FiniteLocallyFreeSheaf RationalDifferenceConnection

universe u

variable {X : Scheme.{u}} [IsIntegral X] (σ : X ≅ X)
    {I : X.IdealSheafData} [Nonempty I.support.compl]
    {U V : X.Opens} [Nonempty V] (hU : IsAffineOpen U) (hI : I.support.compl = U)
    (h : U ≤ σ.hom ⁻¹ᵁ V) (E : FiniteLocallyFreeSheaf X)
    (a : Γ(E.obj, U) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback σ.hom).obj E.obj, U))

local notation "C" => RelativeDifferenceConnection.mk E (isoOnAffineComplement hU hI E a)
local notation "A" => Functor.obj (toRational σ I) C

/-- Starting with a section on any open containing the image of the
pole complement, apply the rational shift by pulling back the section
and then applying the inverse affine linearization. -/
theorem frobenius_toRational_isoOnAffineComplement (s : Γ(E.obj, V)) :
    letI : Nonempty U := hI ▸ (inferInstance : Nonempty I.support.compl)
    (A).toFrobeniusModule.obj.frobenius (E.sectionsToGenericFiber V s) =
      E.sectionsToGenericFiber U (a.symm (σ.hom.pullbackSectionsLE E.obj V U h s)) := by
  subst U
  erw [toFrobeniusModule_frobenius_apply_eq_connectionIso_inv_pullbackGenericSemilinear,
    toRational_obj_connectionIso, rationalIso_inv, mk_iso, Category.assoc,
    ← sectionsToGenericFiber_pullbackSectionsLE σ.hom E h s,
    genericFiberOnOpen_map_sectionsToGenericFiber _ hU,
    toModuleHom_isoOnAffineComplement_inv, affineOpenHomEquiv_comp, affineOpenHomEquiv_map,
    isoOfAffineOpenSections_inv, Equiv.apply_symm_apply]
  have hcancel (z : Γ((Scheme.Modules.pullback σ.hom).obj E.obj, I.support.compl)) :
      (eqToHom (pullback_obj_obj σ.hom E)).appₗ I.support.compl
        ((eqToHom (pullback_obj_obj σ.hom E).symm).app I.support.compl z) = z := by
    rw [Hom.appₗ_apply, ← Hom.comp_app_apply, eqToHom_trans, eqToHom_refl]
    rfl
  change E.sectionsToGenericFiber _ (a.symm ((eqToHom (pullback_obj_obj σ.hom E)).appₗ _
    ((eqToHom (pullback_obj_obj σ.hom E).symm).app _ (σ.hom.pullbackSectionsLE _ _ _ h s)))) = _
  rw [hcancel]

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
