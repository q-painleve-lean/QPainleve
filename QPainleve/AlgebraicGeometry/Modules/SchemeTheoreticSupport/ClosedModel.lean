/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.AffineSupport
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-! # Closed models of a family under base change -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Z : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]

/-- Every closed model of a module contains its annihilator subscheme
as a closed subscheme. -/
theorem exists_isClosedImmersion_annihilator
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (i : Z ⟶ X)
    [IsClosedImmersion i] {N : Z.Modules} (e : M ≅ (pushforward i).obj N) :
    ∃ j : (M.annihilator hM).subscheme ⟶ Z,
      IsClosedImmersion j ∧ j ≫ i = (M.annihilator hM).subschemeι := by
  let I := M.annihilator hM
  have hi : i.ker ≤ I.subschemeι.ker := by
    rw [I.ker_subschemeι]
    exact ker_le_annihilator_of_iso_pushforward hM i e
  exact ⟨IsClosedImmersion.lift i I.subschemeι hi, inferInstance,
    IsClosedImmersion.lift_fac _ _ _⟩

variable {S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} {f : X ⟶ S}

omit [M.IsQuasicoherent] in
/-- An affine model of the original sheaf gives a model of its pullback
on any cartesian square, using the canonical comparison. -/
theorem nonempty_iso_pushforward_of_isPullback {W : Scheme.{u}}
    {i : Z ⟶ X} [IsAffineHom i] {a : W ⟶ Z} {b : W ⟶ Y} (K : IsPullback a b i p)
    {N : Z.Modules} [N.IsQuasicoherent] (e : M ≅ (pushforward i).obj N) :
    Nonempty ((pullback p).obj M ≅ (pushforward b).obj ((pullback a).obj N)) := by
  have := isIso_pushforwardBaseChange_app_of_isAffineHom K N
  exact ⟨(pullback p).mapIso e ≪≫ asIso ((pushforwardBaseChange K.toCommSq).app N)⟩

/-- A finite closed model stays a finite carrier for the pulled family.
Its scheme-theoretic support can get smaller after base change. -/
theorem isFinite_annihilator_pullback_comp_of_iso_pushforward
    (H : IsPullback p q f g) (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ f)]
    {N : Z.Modules} [N.IsQuasicoherent] (e : M ≅ (pushforward i).obj N)
    (hP : ∀ U : Y.affineOpens, Module.Finite Γ(Y, U) Γ((pullback p).obj M, U)) :
    IsFinite ((((pullback p).obj M).annihilator hP).subschemeι ≫ q) := by
  let j := Limits.pullback.snd i p
  have K := IsPullback.of_hasPullback i p
  have : IsFinite (j ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (K.paste_vert H) inferInstance
  obtain ⟨a⟩ := M.nonempty_iso_pushforward_of_isPullback K e
  obtain ⟨l, hl, he⟩ := ((pullback p).obj M).exists_isClosedImmersion_annihilator hP j a
  rw [← he, Category.assoc]
  infer_instance

variable (f) (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

include hM in
/-- Finiteness of scheme-theoretic support is preserved by base
change, even when the pulled back support acquires extra equations. -/
theorem isFinite_annihilator_pullback_comp (H : IsPullback p q f g)
    (hP : ∀ U : Y.affineOpens, Module.Finite Γ(Y, U) Γ((pullback p).obj M, U)) :
    IsFinite ((((pullback p).obj M).annihilator hP).subschemeι ≫ q) := by
  let i := (M.annihilator hM).subschemeι
  let e : M ≅ (pushforward i).obj ((pullback i).obj M) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M)
  exact M.isFinite_annihilator_pullback_comp_of_iso_pushforward H i e hP

end AlgebraicGeometry.Scheme.Modules
