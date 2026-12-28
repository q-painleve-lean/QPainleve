/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.FiniteFlat
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.AffineSupport
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-! # Fibrewise ranks and the direct image on finite support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S : Scheme.{u}} (f : X ⟶ S) {M : X.Modules}

/-- A direct image from a finite model of a flat family is a vector
bundle of rank r as soon as the geometric fibre direct images have rank r.
This includes non-Noetherian bases and non-flat finite morphisms. -/
theorem exists_fixedRank_pushforward_of_finite_model
    (i : Y ⟶ X) [IsAffineHom i] [IsFinite (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ (pushforward i).obj N)
    (hf : M.IsFlatOver f) {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      ∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) r,
        Nonempty (E.obj.obj ≅ (pushforward (Limits.pullback.snd f g)).obj
          ((pullback (Limits.pullback.fst f g)).obj M))) :
    ∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
      Nonempty (E.obj.obj ≅ (pushforward f).obj M) := by
  have := isQuasicoherent_pushforward_of_iso_pushforward f i e
  have := isFiniteType_pushforward_of_iso_pushforward f i e
  have hflat := (isFlatOver_pushforward_iff_of_iso_pushforward f i e (𝟙 S)).mpr
    (by rwa [Category.comp_id])
  apply exists_fixedRank_of_flat_of_geometric hflat
  intro K _ _ g
  let H := IsPullback.of_hasPullback f g
  have := isIso_pushforwardBaseChange_app_of_iso_pushforward H i e
  obtain ⟨E, ⟨e'⟩⟩ := h K g
  exact ⟨E, ⟨e' ≪≫ (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm⟩⟩

/-- The criterion on the scheme-theoretic support needs no choice of a
finite presentation, on the ambient scheme or on the support. -/
theorem exists_fixedRank_pushforward_of_finite_support [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]
    (hf : M.IsFlatOver f) {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      ∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) r,
        Nonempty (E.obj.obj ≅ (pushforward (Limits.pullback.snd f g)).obj
          ((pullback (Limits.pullback.fst f g)).obj M))) :
    ∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
      Nonempty (E.obj.obj ≅ (pushforward f).obj M) := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  let i := (M.annihilator hM).subschemeι
  obtain ⟨N, ⟨e⟩⟩ := M.exists_iso_pushforward_subschemeι_annihilator hM
  have := isQuasicoherent_of_iso_pushforward i e
  have : N.IsFiniteType := SheafOfModules.IsFiniteType.of_iso
    (R := (M.annihilator hM).subscheme.ringCatSheaf) (pullbackIsoOfIsoPushforward i e)
  exact exists_fixedRank_pushforward_of_finite_model f i e hf h

end AlgebraicGeometry.Scheme.Modules
