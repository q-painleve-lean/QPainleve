/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.AffineSupport

/-! # Preservation of the rank of the direct image under base change -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X}
    {g : S' ⟶ S} (M : X.Modules)

/-- If the comparison is invertible, a direct image of fixed rank
retains that rank on the new base. -/
theorem isVectorBundleOfRank_pushforward_of_isIso_pushforwardBaseChange
    (w : CommSq q f' f g) [IsIso ((pushforwardBaseChange w).app M)] {r : ℕ}
    (h : isVectorBundleOfRank S r ((pushforward f).obj M)) :
    isVectorBundleOfRank S' r ((pushforward f').obj ((pullback q).obj M)) :=
  (isVectorBundleOfRank S' r).prop_of_iso (asIso ((pushforwardBaseChange w).app M))
    (isVectorBundleOfRank_pullback g h)

variable [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))

/-- Fixed rank of the direct image is preserved under pullback via the
canonical comparison map. Only affineness of the support is used here. -/
theorem isVectorBundleOfRank_pushforward_of_isPullback (H : IsPullback q f' f g)
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    {r : ℕ} (h : isVectorBundleOfRank S r ((pushforward f).obj M)) :
    isVectorBundleOfRank S' r ((pushforward f').obj ((pullback q).obj M)) := by
  have := isIso_pushforwardBaseChange_app_of_affine_support H M hM
  exact M.isVectorBundleOfRank_pushforward_of_isIso_pushforwardBaseChange H.toCommSq h

end AlgebraicGeometry.Scheme.Modules
