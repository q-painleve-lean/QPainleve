/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Rank
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # The constant rank criterion for families with finite support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X}
    {g : S' ⟶ S} (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))

/-- Fixed rank of the direct image is preserved under pullback via the
canonical comparison map. Only affineness of the support is used here. -/
theorem isVectorBundleOfRank_pushforward_of_isPullback (H : IsPullback q f' f g)
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    {r : ℕ} (h : isVectorBundleOfRank S r ((pushforward f).obj M)) :
    isVectorBundleOfRank S' r ((pushforward f').obj ((pullback q).obj M)) := by
  have := isIso_pushforwardBaseChange_app_of_affine_support H M hM
  exact (isVectorBundleOfRank S' r).prop_of_iso (asIso ((pushforwardBaseChange H.toCommSq).app M))
    (isVectorBundleOfRank_pullback g h)

variable (f) [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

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
  refine ⟨?_, fun h ↦ isVectorBundleOfRank_pushforward_of_finite_support f hM h.1 h.2⟩
  intro h
  refine ⟨(isFlatOver_iff_pushforward_of_affine_support f M hM).mpr ?_, fun _ _ _ g ↦ ?_⟩
  · exact isFlatOver_of_isFiniteLocallyFree (𝟙 S) (isVectorBundleOfRank_iff.mp h).choose
  · exact M.isVectorBundleOfRank_pushforward_of_isPullback hM (.of_hasPullback f g) h

end AlgebraicGeometry.Scheme.Modules
