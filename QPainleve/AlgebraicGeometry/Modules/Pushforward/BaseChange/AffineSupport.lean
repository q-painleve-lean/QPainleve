/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Composition
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-! # Arbitrary base change for direct image on affine support -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S X' S' : Scheme.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X} {g : S' ⟶ S}

/-- An affine model of the original sheaf gives a model of its pullback
on any cartesian square, using the canonical comparison. -/
theorem nonempty_iso_pushforward_of_isPullback (M : X.Modules) {Z W : Scheme.{u}}
    {p : Y ⟶ X}
    {i : Z ⟶ X} [IsAffineHom i] {a : W ⟶ Z} {b : W ⟶ Y} (K : IsPullback a b i p)
    {N : Z.Modules} [N.IsQuasicoherent] (e : M ≅ (pushforward i).obj N) :
    Nonempty ((pullback p).obj M ≅ (pushforward b).obj ((pullback a).obj N)) := by
  have := isIso_pushforwardBaseChange_app_of_isAffineHom K N
  exact ⟨(pullback p).mapIso e ≪≫ asIso ((pushforwardBaseChange K.toCommSq).app N)⟩

/-- A closed model pulls back to a model on every cartesian square.
Quasi-coherence need only be known on the ambient scheme. -/
theorem nonempty_iso_pushforward_of_isPullback_of_isClosedImmersion
    (M : X.Modules) [M.IsQuasicoherent] {Z W : Scheme.{u}} {p : Y ⟶ X}
    {i : Z ⟶ X} [IsClosedImmersion i] {a : W ⟶ Z} {b : W ⟶ Y} (K : IsPullback a b i p)
    {N : Z.Modules} (e : M ≅ (pushforward i).obj N) :
    Nonempty ((pullback p).obj M ≅ (pushforward b).obj ((pullback a).obj N)) := by
  have := M.isQuasicoherent_of_iso_pushforward e
  exact M.nonempty_iso_pushforward_of_isPullback K e

/-- It suffices that the sheaf be an affine direct image from a
scheme affine over the base. The ambient morphism need not be affine,
quasi-compact or separated. -/
theorem isIso_pushforwardBaseChange_app_of_iso_pushforward
    (H : IsPullback q f' f g) (i : Y ⟶ X) [IsAffineHom i] [IsAffineHom (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] {M : X.Modules} (e : M ≅ (pushforward i).obj N) :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) := by
  let U := IsPullback.of_hasPullback i q
  have := isIso_pushforwardBaseChange_app_of_isAffineHom U N
  rw [NatTrans.isIso_app_iff_of_iso _ e,
    isIso_pushforwardBaseChange_app_pushforward_iff U.toCommSq H.toCommSq N]
  exact isIso_pushforwardBaseChange_app_of_isAffineHom (U.paste_vert H) N

/-- For a finite type quasi-coherent module whose scheme-theoretic
support is affine over the base, the canonical base change map is
invertible after every change of base. -/
theorem isIso_pushforwardBaseChange_app_of_affine_support
    (H : IsPullback q f' f g) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)] :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) := by
  let i := (M.annihilator hM).subschemeι
  let e : M ≅ (pushforward i).obj ((pullback i).obj M) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M)
  exact isIso_pushforwardBaseChange_app_of_iso_pushforward H i e

end AlgebraicGeometry.Scheme.Modules
