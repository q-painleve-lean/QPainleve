/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Composition
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-! # Arbitrary base change for direct image on affine support -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S X' S' : Scheme.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X} {g : S' ⟶ S}

/-- On the scheme-theoretic support, the unit identifies the sheaf with
the direct image of its canonical restriction. -/
theorem isIso_unit_app_subschemeι_annihilator (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val)) :
    IsIso ((pullbackPushforwardAdjunction (M.annihilator hM).subschemeι).unit.app M) := by
  obtain ⟨N, ⟨e⟩⟩ := M.exists_iso_pushforward_subschemeι_annihilator hM
  rw [NatTrans.isIso_app_iff_of_iso _ e]
  infer_instance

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
  have := M.isIso_unit_app_subschemeι_annihilator hM
  let e : M ≅ (pushforward i).obj ((pullback i).obj M) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M)
  exact isIso_pushforwardBaseChange_app_of_iso_pushforward H i e

end AlgebraicGeometry.Scheme.Modules
