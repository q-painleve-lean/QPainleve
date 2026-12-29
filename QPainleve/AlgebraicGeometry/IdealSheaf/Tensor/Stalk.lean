/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk.Basic
public import QPainleve.AlgebraicGeometry.IdealSheaf.QuotientSequence

/-!
# Stalks of sheaves restricted to closed subschemes

A local trivialization identifies the stalk of a twisted structure sheaf of a closed
subscheme with the ambient local ring modulo the stalk ideal.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- A twist by a sheaf free of rank one at the point does not change the isomorphism class of the
stalk of the structure sheaf of a closed subscheme over the ambient local ring. -/
theorem nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme
    (L : X.Modules) (p : X)
    (hL : Nonempty (L.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p)) :
    Nonempty ((L ⊗ I.pushforwardSubscheme).presheaf.stalk p ≃ₗ[X.presheaf.stalk p]
      (X.presheaf.stalk p ⧸ I.stalkIdeal p)) := by
  obtain ⟨e⟩ := hL
  exact ⟨tensorStalkEquivOfLeft p L I.pushforwardSubscheme e ≪≫ₗ
    (I.stalkQuotientEquivPushforwardSubscheme p).symm⟩

end AlgebraicGeometry.Scheme.IdealSheafData
