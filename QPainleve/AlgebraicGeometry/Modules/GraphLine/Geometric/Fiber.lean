/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # The geometric graph-line condition -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- Each geometric fibre is a line on a section of the fibre projection.
No choices of sections are part of the family. -/
def HasGeometricGraphLines : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
    ∃ (σ : SplitEpi (Limits.pullback.snd f g)) (L : InvertibleSheaf (Spec (.of K))),
      Nonempty ((pullback (Limits.pullback.fst f g)).obj M ≅
        (pushforward σ.section_).obj L.obj)

/-- A presentation on each geometric fibre characterizes the condition. -/
theorem hasGeometricGraphLines_iff : M.HasGeometricGraphLines f ↔
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
    ∃ (σ : SplitEpi (Limits.pullback.snd f g)) (L : InvertibleSheaf (Spec (.of K))),
      Nonempty ((pullback (Limits.pullback.fst f g)).obj M ≅
        (pushforward σ.section_).obj L.obj) := Iff.rfl

/-- Isomorphic families have the same graph lines on geometric fibres. -/
theorem HasGeometricGraphLines.of_iso {M N : X.Modules} {f : X ⟶ S}
    (h : M.HasGeometricGraphLines f) (e : M ≅ N) : N.HasGeometricGraphLines f := by
  apply (N.hasGeometricGraphLines_iff f).mpr
  intro K _ _ g
  obtain ⟨σ, L, ⟨a⟩⟩ := (M.hasGeometricGraphLines_iff f).mp h K g
  exact ⟨σ, L, ⟨(pullback (Limits.pullback.fst f g)).mapIso e.symm ≪≫ a⟩⟩

/-- The geometric graph-line condition is preserved by arbitrary base change. -/
theorem HasGeometricGraphLines.of_isPullback {X S Y T : Scheme.{u}} {M : X.Modules}
    {f : X ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S}
    (h : M.HasGeometricGraphLines f) (H : IsPullback p q f g) :
    ((pullback p).obj M).HasGeometricGraphLines q := by
  apply (hasGeometricGraphLines_iff _ _).mpr
  intro K _ _ t
  obtain ⟨σ, L, ⟨e⟩⟩ := (M.hasGeometricGraphLines_iff f).mp h K (t ≫ g)
  have D := (IsPullback.of_hasPullback q t).paste_horiz H
  refine ⟨⟨σ.section_ ≫ inv D.isoPullback.hom, ?_⟩, L, ⟨?_⟩⟩
  · rw [Category.assoc, IsIso.Iso.inv_hom, D.isoPullback_inv_snd, σ.id]
  · have C : CommSq (Limits.pullback.fst q t) D.isoPullback.hom p
        (Limits.pullback.fst f (t ≫ g)) := ⟨D.isoPullback_hom_fst.symm⟩
    exact (pullbackCompIsoOfCommSq C).app M ≪≫ (pullback D.isoPullback.hom).mapIso e ≪≫
      D.isoPullback.hom.pullbackIsoPushforwardInv.app _ ≪≫
      (pushforwardComp σ.section_ (inv D.isoPullback.hom)).app L.obj

end AlgebraicGeometry.Scheme.Modules
