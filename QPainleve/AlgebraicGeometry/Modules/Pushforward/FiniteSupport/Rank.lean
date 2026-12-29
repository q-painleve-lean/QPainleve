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

/-- To detect a fixed rank for the direct image of a flat
family on a finite model, the cartesian testing square may vary with
the point. No flatness is required of its horizontal maps. -/
theorem isVectorBundleOfRank_pushforward_of_flat_of_exists
    (i : Y ⟶ X) [IsAffineHom i] [IsFinite (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ (pushforward i).obj N)
    (hf : M.IsFlatOver f) {r : ℕ}
    (h : ∀ s : S, ∃ (T Z : Scheme.{u}) (g : T ⟶ S) (p : Z ⟶ X) (q : Z ⟶ T),
      s ∈ Set.range g ∧ IsPullback p q f g ∧
        isVectorBundleOfRank T r ((pushforward q).obj ((pullback p).obj M))) :
    isVectorBundleOfRank S r ((pushforward f).obj M) := by
  have := isQuasicoherent_pushforward_of_iso_pushforward f i e
  have := isFiniteType_pushforward_of_iso_pushforward f i e
  have hflat := isFlatOver_pushforward_iff_of_iso_pushforward f i e (𝟙 S)
  rw [Category.comp_id] at hflat
  apply isVectorBundleOfRank_of_flat_of_exists_pullback (hflat.mpr hf)
  intro s
  obtain ⟨T, Z, g, p, q, hs, H, hr⟩ := h s
  have := isIso_pushforwardBaseChange_app_of_iso_pushforward H i e
  exact ⟨T, g, hs, (isVectorBundleOfRank T r).prop_of_iso
    (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm hr⟩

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
  apply isVectorBundleOfRank_pushforward_of_flat_of_exists f i e hf
  intro s
  let g := S.fromSpecAlgebraicClosure s
  exact ⟨_, _, g, _, _, ⟨default, S.fromSpecAlgebraicClosure_apply s _⟩,
    IsPullback.of_hasPullback f g, h _ g⟩

end AlgebraicGeometry.Scheme.Modules
