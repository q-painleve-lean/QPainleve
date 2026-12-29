/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.ClosedModel

/-! # Testing graph lines on a closed model affine over the base -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T Z : Scheme.{u}} (f : X ⟶ S) (M : Core X.Modules)

/-- If a finite type family is carried by a closed subscheme affine
over the base, the graph condition is equivalent to invertibility of its
direct image. The carrier may be larger than the support. -/
theorem graphLineProperty_iff_of_iso_pushforward
    [M.of.IsQuasicoherent] [M.of.IsFiniteType] (i : Z ⟶ X)
    [IsClosedImmersion i] [IsAffineHom (i ≫ f)]
    {N : Z.Modules} (e : M.of ≅ (pushforward i).obj N) :
    f.graphLineProperty M ↔ SheafOfModules.isInvertible S ((pushforward f).obj M.of) := by
  let hM := fun U : X.affineOpens ↦ M.of.finite_sections_of_isAffineOpen _ U.property
  obtain ⟨j, hj, he⟩ := M.of.exists_isClosedImmersion_annihilator hM i e
  rw [graphLineProperty_iff]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨inferInstance, hM, ?_, h⟩⟩
  rw [← he, Category.assoc]
  infer_instance

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S}

/-- In a cartesian test square one can use the pullback of a closed
model. This does not require that taking the annihilator of the sheaf
commute with pullback. -/
theorem graphLineProperty_pullback_iff_of_iso_pushforward
    [M.of.IsQuasicoherent] [M.of.IsFiniteType] (H : IsPullback p q f g)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsAffineHom (i ≫ f)]
    {N : Z.Modules} (e : M.of ≅ (pushforward i).obj N) :
    q.graphLineProperty ((pullback p).core.obj M) ↔
      SheafOfModules.isInvertible T ((pullback g).obj ((pushforward f).obj M.of)) := by
  let a : (pullback i).obj M.of ≅ N :=
    (pullback i).mapIso e ≪≫ asIso ((pullbackPushforwardAdjunction i).counit.app N)
  have : N.IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso a inferInstance
  let j := Limits.pullback.snd i p
  have K := IsPullback.of_hasPullback i p
  have : IsAffineHom (j ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (K.paste_vert H) inferInstance
  have := isIso_pushforwardBaseChange_app_of_iso_pushforward H i e
  obtain ⟨a⟩ := M.of.nonempty_iso_pushforward_of_isPullback K e
  refine (q.graphLineProperty_iff_of_iso_pushforward _ j a).trans ?_
  exact (SheafOfModules.isInvertible T).prop_iff_of_iso
    (asIso ((pushforwardBaseChange H.toCommSq).app M.of)).symm

/-- On affine support the graph condition after base change tests
the original direct image, with no choice of model. -/
theorem graphLineProperty_pullback_iff_of_affine_support
    [M.of.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U))
    [IsAffineHom ((M.of.annihilator hM).subschemeι ≫ f)] (H : IsPullback p q f g) :
    q.graphLineProperty ((pullback p).core.obj M) ↔
      SheafOfModules.isInvertible T ((pullback g).obj ((pushforward f).obj M.of)) := by
  have := M.of.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  let i := (M.of.annihilator hM).subschemeι
  let e : M.of ≅ (pushforward i).obj ((pullback i).obj M.of) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M.of)
  exact graphLineProperty_pullback_iff_of_iso_pushforward f M H i e

end AlgebraicGeometry.Scheme.Hom
