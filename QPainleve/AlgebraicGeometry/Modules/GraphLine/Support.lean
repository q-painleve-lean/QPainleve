/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Invertible
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Basic

/-! # Recognition of a section by a line on the base -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

/-- If the scheme-theoretic support is affine over the base and the
direct image is a line, then the support projects isomorphically to
the base. Affineness of the ambient scheme over the base is unnecessary. -/
theorem isIso_support_of_invertible_pushforward
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    (hL : SheafOfModules.isInvertible S ((pushforward f).obj M)) :
    IsIso ((M.annihilator hM).subschemeι ≫ f) := by
  let i := (M.annihilator hM).subschemeι
  let N := (pullback i).obj M
  refine (i ≫ f).isIso_of_invertible_pushforward N (fun U ↦ ?_) ?_
  · exact M.faithfulSMul_on_support hM ⟨_, U.property.preimage (i ≫ f)⟩
  · let e := asIso ((pullbackPushforwardAdjunction i).unit.app M)
    exact (SheafOfModules.isInvertible S).prop_of_iso
      ((pushforward f).mapIso e ≪≫ (pushforwardComp i f).app N) hL

end AlgebraicGeometry.Scheme.Hom
