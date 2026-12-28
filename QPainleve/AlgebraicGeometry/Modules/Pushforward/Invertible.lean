/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PicardGroup.Faithful
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback

/-! # An affine morphism carrying a faithful module to a line -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Over an affine open where the direct image is invertible, a
faithful action on sections identifies the two rings of functions. -/
theorem isIso_app_of_invertible_pushforward (M : X.Modules) (U : S.Opens)
    [FaithfulSMul Γ(X, f ⁻¹ᵁ U) Γ(M, f ⁻¹ᵁ U)]
    [h : Module.Invertible Γ(S, U) Γ((pushforward f).obj M, U)] : IsIso (f.app U) := by
  let : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Module Γ(S, U) Γ(M, f ⁻¹ᵁ U) := Module.compHom _ (f.app U).hom
  have : IsScalarTower Γ(S, U) Γ(X, f ⁻¹ᵁ U) Γ(M, f ⁻¹ᵁ U) :=
    ⟨fun r s m ↦ mul_smul ((f.app U).hom r) s m⟩
  have : Module.Invertible Γ(S, U) Γ(M, f ⁻¹ᵁ U) := h
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (Module.Invertible.bijective_algebraMap_of_faithfulSMul Γ(S, U) Γ(X, f ⁻¹ᵁ U) Γ(M, f ⁻¹ᵁ U))

/-- An affine morphism is an isomorphism if a module faithful on
preimages of affine opens has invertible direct image. -/
theorem isIso_of_invertible_pushforward [IsAffineHom f] (M : X.Modules)
    (h : ∀ U : S.affineOpens, FaithfulSMul Γ(X, f ⁻¹ᵁ U.val) Γ(M, f ⁻¹ᵁ U.val))
    (hL : SheafOfModules.isInvertible S ((pushforward f).obj M)) : IsIso f := by
  refine isIso_of_forall_isIso_app_preimage f (𝟙 S) fun U ↦ ?_
  have := h U
  have := InvertibleSheaf.invertible_sections_of_isAffineOpen
    ⟨(pushforward f).obj M, hL⟩ U.property
  exact f.isIso_app_of_invertible_pushforward M U.val

end AlgebraicGeometry.Scheme.Hom
