/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.SectionsMap
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import QPainleve.RingTheory.Length.FiniteType
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.RingTheory.Length

/-! # Colength of inverse images under bundle morphisms -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {E : FiniteLocallyFreeSheaf X}
    {A : X.Opens} [Nonempty A] (hA : IsAffineOpen A)
    (S : Submodule Γ(X, A) Γ(E.obj, A))

variable [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1)
    {F : FiniteLocallyFreeSheaf X} (i : F ⟶ E)
    (hi : LinearMap.range ((genericFiber X).map i).hom.hom ≤
      Submodule.span X.functionField (E.sectionsToGenericFiber A '' S))

include hA hX hi in
/-- If the generic image lies in the span of the prescribed sections, their
inverse image has finite colength on an affine open of a curve. -/
theorem isFiniteLength_quotient_comap_appₗ :
    IsFiniteLength Γ(X, A) (Γ(F.obj, A) ⧸ S.comap (i.hom.appₗ A)) := by
  have : IsNoetherianRing Γ(X, A) := IsLocallyNoetherian.component_noetherian ⟨A, hA⟩
  have : Ring.KrullDimLE 1 Γ(X, A) := by
    rw [Ring.krullDimLE_iff, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, A)]
    exact hA.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX
  have := finite_sections_of_isAffineOpen F.obj A hA
  exact Module.IsTorsion.isFiniteLength ((isTorsion_quotient_comap_appₗ_iff hA S i).mpr hi)

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

include hA hX hi in
/-- Over a Jacobson base the quotient by the inverse image is finite over the base ring. -/
theorem finite_quotient_comap_appₗ (k : Type u) [CommRing k] [IsJacobsonRing k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    Module.Finite k (Γ(F.obj, A) ⧸ S.comap (i.hom.appₗ A)) := by
  have := finiteType_sections_of_locallyOfFiniteType k X ⟨A, hA⟩
  exact (isFiniteLength_quotient_comap_appₗ hA S hX i hi).finite_of_finiteType k

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
