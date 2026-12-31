/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Evaluation.BaseChange

/-! # Evaluation on specializing families -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- For a specializing map, evaluation can be tested after base changes
whose images contain a specialization of each point of the target,
provided the direct image comparison is invertible there. -/
theorem isIso_counit_iff_of_isIso_pushforwardBaseChange_of_specializes
    {X S : Scheme.{u}} (f : X ⟶ S) (hf : SpecializingMap f)
    (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree X ((pullback f).obj ((pushforward f).obj E.obj)))
    {J : Type*} {T Y : J → Scheme.{u}} {g : ∀ j, T j ⟶ S}
    {i : ∀ j, Y j ⟶ X} {p : ∀ j, Y j ⟶ T j}
    (H : ∀ j, IsPullback (i j) (p j) f (g j))
    (hc : ∀ s : S, ∃ j, ∃ y : T j, s ⤳ g j y)
    (hb : ∀ j, IsIso ((pushforwardBaseChange (H j).toCommSq).app E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) ↔
      ∀ j, IsIso ((pullbackPushforwardAdjunction (p j)).counit.app
        ((pullback (i j)).obj E.obj)) := by
  have ht (x : X) : ∃ j, ∃ y : Y j, x ⤳ i j y := by
    obtain ⟨j, t, ht⟩ := hc (f x)
    obtain ⟨z, hz, hf⟩ := hf ht
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback (H j) z t hf
    exact ⟨j, y, hy.symm ▸ hz⟩
  rw [Hom.isIso_iff_forall_isIso_pullback_of_specializes (E := ⟨_, hP⟩) (F := E) _ i ht]
  apply forall_congr'
  intro j
  have := hb j
  exact Arrow.isIso_iff_isIso_of_isIso (pullbackCounitArrowIso (H j).toCommSq E.obj).hom

end AlgebraicGeometry.Scheme.Modules
