/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-! # The constant rank criterion for families with finite support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

include hM in
/-- For finite support, the direct image has fixed rank r precisely when
the family is flat over the base and every geometric fibre direct image
has rank r. -/
theorem isVectorBundleOfRank_pushforward_iff (r : ℕ) :
    isVectorBundleOfRank S r ((pushforward f).obj M) ↔
    M.IsFlatOver f ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        isVectorBundleOfRank (Spec (.of K)) r ((pushforward (Limits.pullback.snd f g)).obj
          ((pullback (Limits.pullback.fst f g)).obj M)) := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  let i := (M.annihilator hM).subschemeι
  have := M.isIso_unit_app_subschemeι_annihilator hM
  let e : M ≅ (pushforward i).obj ((pullback i).obj M) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M)
  exact isVectorBundleOfRank_pushforward_iff_of_finite_model f i e r

end AlgebraicGeometry.Scheme.Modules
