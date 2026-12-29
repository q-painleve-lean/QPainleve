/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.FiniteFlat
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.AffineSupport
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Rank
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # Fibrewise ranks and the direct image on finite support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S : Scheme.{u}} (f : X ⟶ S) {M : X.Modules}

/-- For an affine direct image from a scheme finite over the base, the
pushforward has fixed rank precisely when the family is flat over the
base and the geometric fibre direct images have that rank. -/
theorem isVectorBundleOfRank_pushforward_iff_of_finite_model
    (i : Y ⟶ X) [IsAffineHom i] [IsFinite (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ (pushforward i).obj N)
    (r : ℕ) :
    isVectorBundleOfRank S r ((pushforward f).obj M) ↔
    M.IsFlatOver f ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        isVectorBundleOfRank (Spec (.of K)) r ((pushforward (Limits.pullback.snd f g)).obj
          ((pullback (Limits.pullback.fst f g)).obj M)) := by
  have hflat := isFlatOver_pushforward_iff_of_iso_pushforward f i e (𝟙 S)
  rw [Category.comp_id] at hflat
  constructor
  · intro h
    obtain ⟨hfree, _⟩ := isVectorBundleOfRank_iff.mp h
    refine ⟨hflat.mp (isFlatOver_of_isFiniteLocallyFree (𝟙 S) hfree), fun _ _ _ g ↦ ?_⟩
    let H := IsPullback.of_hasPullback f g
    have := isIso_pushforwardBaseChange_app_of_iso_pushforward H i e
    exact M.isVectorBundleOfRank_pushforward_of_isIso_pushforwardBaseChange H.toCommSq h
  rintro ⟨hf, h⟩
  have := isQuasicoherent_pushforward_of_iso_pushforward f i e
  have := isFiniteType_pushforward_of_iso_pushforward f i e
  apply isVectorBundleOfRank_of_flat_of_geometric (hflat.mpr hf)
  intro K _ _ g
  let H := IsPullback.of_hasPullback f g
  have := isIso_pushforwardBaseChange_app_of_iso_pushforward H i e
  exact (isVectorBundleOfRank _ r).prop_of_iso
    (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm (h K g)

end AlgebraicGeometry.Scheme.Modules
