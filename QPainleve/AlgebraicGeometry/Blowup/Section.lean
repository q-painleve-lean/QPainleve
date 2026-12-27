/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Section.Basic

/-!
# Base change for a blowup along a closed section

The comparison for the chosen categorical pullback extends to any cartesian
square by transporting the center along the pullback isomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace CategoryTheory.IsPullback

variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- In a cartesian square over a smooth family, the pullback of a closed
section lifts the original section and induces a cartesian square of blowups. -/
theorem exists_section_blowup_pullback {S' X' : Scheme.{u}}
    [Smooth f] {g : S' ⟶ S} {π : X' ⟶ X} {f' : X' ⟶ S'}
    (h : IsPullback π f' f g) (t : S ⟶ X) [IsClosedImmersion t] (ht : t ≫ f = 𝟙 S) :
    ∃ (t' : S' ⟶ X') (_ : IsClosedImmersion t') (σ : t'.ker.blowup ⟶ t.ker.blowup),
      t' ≫ f' = 𝟙 S' ∧ t' ≫ π = g ≫ t ∧
        IsPullback t'.ker.blowupToBase σ π t.ker.blowupToBase := by
  let t' := h.lift (g ≫ t) (𝟙 S') (by simp [ht])
  have ht' : t' ≫ f' = 𝟙 S' := h.lift_snd _ _ _
  have hcomm : t' ≫ π = g ≫ t := h.lift_fst _ _ _
  have hp : IsPullback t' g π t :=
    IsPullback.of_right (by rw [ht', ht]; exact .id_horiz g) hcomm h.flip
  have : IsClosedImmersion t' := MorphismProperty.of_isPullback hp.flip inferInstance
  have hk := ker_eq_comap_of_isPullback t hp
  let e := h.isoPullback
  let a := SplitEpi.mk t ht
  have hker : t'.ker = (a.pullback g).section_.ker.comap e.hom := by
    rw [a.ker_pullback_section, ← comap_comp, h.isoPullback_hom_fst]
    exact hk
  let u := (a.pullback g).section_.ker.blowupMapOfEq hker
  let v := t.ker.blowupMapOfEq (a.ker_pullback_section g)
  refine ⟨t', ‹_›, u ≫ v, ht', hcomm, ?_⟩
  have ha := (a.pullback g).section_.ker.isPullback_blowupMapOfEq_of_flat hker
  have hb := a.isPullback_blowupMapOfEq_ker_pullback_section g
  simpa only [e, h.isoPullback_hom_fst] using ha.paste_vert hb

end CategoryTheory.IsPullback
