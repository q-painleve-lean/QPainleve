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
theorem isVectorBundleOfRank_pushforward_of_finite_model
    (i : Y ⟶ X) [IsAffineHom i] [IsFinite (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ (pushforward i).obj N)
    (hf : M.IsFlatOver f) {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      isVectorBundleOfRank (Spec (.of K)) r ((pushforward (Limits.pullback.snd f g)).obj
        ((pullback (Limits.pullback.fst f g)).obj M))) :
    isVectorBundleOfRank S r ((pushforward f).obj M) := by
  have := isQuasicoherent_pushforward_of_iso_pushforward f i e
  have := isFiniteType_pushforward_of_iso_pushforward f i e
  have hflat := (isFlatOver_pushforward_iff_of_iso_pushforward f i e (𝟙 S)).mpr
    (by rwa [Category.comp_id])
  apply isVectorBundleOfRank_of_flat_of_geometric hflat
  intro K _ _ g
  let H := IsPullback.of_hasPullback f g
  have := isIso_pushforwardBaseChange_app_of_iso_pushforward H i e
  exact (isVectorBundleOfRank _ r).prop_of_iso
    (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm (h K g)

/-- The criterion on the scheme-theoretic support needs no choice of a
finite presentation, on the ambient scheme or on the support. -/
theorem isVectorBundleOfRank_pushforward_of_finite_support [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]
    (hf : M.IsFlatOver f) {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      isVectorBundleOfRank (Spec (.of K)) r ((pushforward (Limits.pullback.snd f g)).obj
        ((pullback (Limits.pullback.fst f g)).obj M))) :
    isVectorBundleOfRank S r ((pushforward f).obj M) := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  let I := M.annihilator hM
  have := isIso_unit_app_of_ker_ideal_le_annihilator I.subschemeι M fun U ↦
    (I.ker_subschemeι.le U).trans_eq (M.annihilator_ideal hM U)
  let e : M ≅ (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj M) :=
    asIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app M)
  exact isVectorBundleOfRank_pushforward_of_finite_model f I.subschemeι e hf h

end AlgebraicGeometry.Scheme.Modules
