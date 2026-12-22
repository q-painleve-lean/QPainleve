/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Picard
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Smooth
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace

/-!
# The canonical bundle of the projective plane

The relative two-forms on the polynomial projective plane over a commutative ring
are isomorphic to `𝒪(-3)`. This is Tau Ceti's calculation for the symmetric algebra of a free
module, `Module.Basis.differentialFormsIsoTwistingSheaf`, along the isomorphism of the standard
basis.
-/

public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R)
local notation "𝒮" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R)
local notation "b" => Pi.basisFun R (Fin 3)

/-- The coefficient morphism is the base map for relative differentials of the plane. -/
local instance planeOver : (ℙ).Over (Spec (.of R)) :=
  ⟨toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 3) R)⟩

local instance planeSmooth : SmoothOfRelativeDimension 2 (ℙ ↘ Spec (.of R)) :=
  smoothOfRelativeDimension_toSpecCoeff R 2

/-- The canonical bundle of the polynomial projective plane over a commutative ring,
given by its sheaf of relative two-forms, is the twist `𝒪(-3)`. -/
def differentialFormsTwoIsoTwistingSheaf :
    (SheafOfModules.exteriorPower (Scheme.sheaf ℙ) 2).obj (Scheme.relativeDifferentials R ℙ) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) R) (-3) :=
  have H : IsPullback (b).polynomialProjIso.hom (ℙ ↘ Spec (.of R))
      (Proj 𝒮 ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact .of_horiz_isIso ⟨(b).polynomialProjIso_hom_over.trans (Category.comp_id _).symm⟩
  (eqToIso (differentialForms_def R ℙ 2)).symm ≪≫ (differentialFormsBaseChangeIso H 2).symm ≪≫
    (Scheme.Modules.pullback _).mapIso (b).differentialFormsIsoTwistingSheaf ≪≫
      (b).polynomialProjIsoPullbackTwistingSheafIso (-3)

end AlgebraicGeometry.Proj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry QPainleve TauCeti.SymmetricAlgebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [CommRing k]

local notation "P" => Proj (homogeneousSubmodule k (Fin 3 → k))
local notation "basis" => Pi.basisFun k (Fin 3)

/-- The canonical class of the projective plane is the class of the twist `𝒪(-3)`. -/
theorem mk_canonicalBundle_projectivePlane :
    mk (Scheme.canonicalBundle k P 2) =
      mk (Proj.symmetricAlgebraTwistingBundle k (Fin 3 → k) (-3)) :=
  (basis).lineBundleClassMk_canonicalBundle

end TauCeti.AlgebraicGeometry.LineBundleClass
