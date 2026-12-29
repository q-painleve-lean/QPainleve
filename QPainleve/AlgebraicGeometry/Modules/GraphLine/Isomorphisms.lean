/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Coincidence
public import QPainleve.CategoryTheory.Discrete.Prod
import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Ideal

/-! # Isomorphisms of graph lines on a test scheme -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) [IsSeparated f] (M N : f.graphLineProperty.FullSubcategory)

/-- On any test scheme the two reconstructed sections agree if and only
if the test map factors through the closed coincidence locus. -/
theorem graphCoincidenceIdeal_le_ker_iff :
    f.graphCoincidenceIdeal M N ≤ g.ker ↔
      H.baseChangeSection (f.graphLineEquiv.inverse.obj M).1.as =
        H.baseChangeSection (f.graphLineEquiv.inverse.obj N).1.as := by
  let s := (f.graphLineEquiv.inverse.obj M).1.as
  let t := (f.graphLineEquiv.inverse.obj N).1.as
  have := s.section_.isClosedImmersion_of_comp_eq_id s.id
  have := t.section_.isClosedImmersion_of_comp_eq_id t.id
  have hm : s.section_.ker = f.graphLineIdeal M := f.graphLineEquiv_inverse_ker M
  have hn : t.section_.ker = f.graphLineIdeal N := f.graphLineEquiv_inverse_ker N
  rw [Scheme.Hom.graphCoincidenceIdeal_def, ← hm, ← hn]
  exact s.map_sup_ker_le_ker_iff t H

/-- All isomorphisms of the sheaves after base change. The first coordinate
is the condition on the test scheme. When it holds, the second is an
arbitrary isomorphism of the two pulled-back lines. -/
def graphLineHomEquiv :
    (H.graphLinePullback.obj M ⟶ H.graphLinePullback.obj N) ≃
      PLift (f.graphCoincidenceIdeal M N ≤ g.ker) ×
        ((InvertibleSheaf.pullback g).core.obj (f.graphLineEquiv.inverse.obj M).2 ⟶
          (InvertibleSheaf.pullback g).core.obj (f.graphLineEquiv.inverse.obj N).2) := by
  have : IsSeparated q := MorphismProperty.of_isPullback H inferInstance
  exact q.graphLineEquiv.fullyFaithfulInverse.homEquiv.trans
    ((Iso.homCongr (H.graphLineInverseIso.symm.app M) (H.graphLineInverseIso.symm.app N)).trans
      (Discrete.prodHomEquiv (H.graphCoincidenceIdeal_le_ker_iff M N)))

/-- The bijection on arrows is conjugation by the natural comparison
of the inverse equivalence. -/
theorem graphLineHomEquiv_snd [IsSeparated q]
    (a : H.graphLinePullback.obj M ⟶ H.graphLinePullback.obj N) :
    (H.graphLineHomEquiv M N a).2 = H.graphLineInverseSndIso.hom.app M ≫
      (q.graphLineEquiv.inverse.map a).2 ≫ H.graphLineInverseSndIso.inv.app N := by
  unfold graphLineHomEquiv
  erw [Equiv.trans_apply, Equiv.trans_apply, Discrete.prodHomEquiv_snd,
    Iso.homCongr_apply, graphLineInverseSndIso_hom_app, graphLineInverseSndIso_inv_app]
  rfl

/-- Recovering an arrow transports the given line isomorphism through the
inverse base-change comparison. -/
theorem graphLineHomEquiv_symm_snd [IsSeparated q]
    (x : PLift (f.graphCoincidenceIdeal M N ≤ g.ker) ×
      ((InvertibleSheaf.pullback g).core.obj (f.graphLineEquiv.inverse.obj M).2 ⟶
        (InvertibleSheaf.pullback g).core.obj (f.graphLineEquiv.inverse.obj N).2)) :
    (q.graphLineEquiv.inverse.map ((H.graphLineHomEquiv M N).symm x)).2 =
      H.graphLineInverseSndIso.inv.app M ≫ x.2 ≫ H.graphLineInverseSndIso.hom.app N := by
  rw [← (H.graphLineHomEquiv M N).apply_symm_apply x, graphLineHomEquiv_snd]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Equiv.apply_symm_apply]
  erw [Category.comp_id]

/-- Classification respects the identity on the pulled-back line. -/
@[simp] theorem graphLineHomEquiv_id :
    (H.graphLineHomEquiv M M (𝟙 _)).2 = 𝟙 _ := by
  have : IsSeparated q := MorphismProperty.of_isPullback H inferInstance
  rw [graphLineHomEquiv_snd, Functor.map_id]
  erw [Category.id_comp, Iso.hom_inv_id_app]
  rfl

/-- Composition of graph isomorphisms corresponds to composition of line isomorphisms. -/
@[simp] theorem graphLineHomEquiv_comp (P : f.graphLineProperty.FullSubcategory)
    (a : H.graphLinePullback.obj M ⟶ H.graphLinePullback.obj N)
    (b : H.graphLinePullback.obj N ⟶ H.graphLinePullback.obj P) :
    (H.graphLineHomEquiv M P (a ≫ b)).2 =
      (H.graphLineHomEquiv M N a).2 ≫ (H.graphLineHomEquiv N P b).2 := by
  have : IsSeparated q := MorphismProperty.of_isPullback H inferInstance
  rw [graphLineHomEquiv_snd, graphLineHomEquiv_snd, graphLineHomEquiv_snd,
    Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [Category.assoc]

/-- An isomorphism already defined on the base gives the ordinary pullback
of its line component. -/
@[simp] theorem graphLineHomEquiv_map (a : M ⟶ N) :
    (H.graphLineHomEquiv M N (H.graphLinePullback.map a)).2 =
      (InvertibleSheaf.pullback g).core.map (f.graphLineEquiv.inverse.map a).2 := by
  have : IsSeparated q := MorphismProperty.of_isPullback H inferInstance
  rw [graphLineHomEquiv_snd]
  erw [← H.graphLineInverseSndIso.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

include H in
omit [IsSeparated f] in
/-- Two graph lines become isomorphic precisely when the base change
kills their coincidence ideal and the two underlying lines become isomorphic. -/
theorem nonempty_iso_pullback_iff_of_graphLineProperty :
    Nonempty ((pullback p).obj M.obj.of ≅ (pullback p).obj N.obj.of) ↔
      f.graphCoincidenceIdeal M N ≤ g.ker ∧
        Nonempty ((pullback g).obj ((pushforward f).obj M.obj.of) ≅
          (pullback g).obj ((pushforward f).obj N.obj.of)) := by
  obtain ⟨s, hs, hm⟩ := f.exists_closed_section_graphLineIdeal M
  obtain ⟨t, ht, hn⟩ := f.exists_closed_section_graphLineIdeal N
  obtain ⟨a⟩ := (H.graphLineIdeal_le_ker_iff_iso_pushforward M (H.baseChangeSection s)).mp
    (by rw [hm, H.ker_section_le_ker_iff_eq])
  obtain ⟨b⟩ := (H.graphLineIdeal_le_ker_iff_iso_pushforward N (H.baseChangeSection t)).mp
    (by rw [hn, H.ker_section_le_ker_iff_eq])
  rw [Scheme.Hom.graphCoincidenceIdeal_def, hm, hn, s.map_sup_ker_le_ker_iff t H]
  constructor
  · rintro ⟨i⟩
    have := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (H.isPullback_baseChangeSection t).flip ht
    let L : InvertibleSheaf S := ⟨_, M.property.isInvertible_pushforward⟩
    let e := a.symm ≪≫ i ≪≫ b
    exact ⟨Scheme.Hom.eq_of_iso_pushforward_line _ _ ((InvertibleSheaf.pullback g).obj L) e,
      ⟨((q.pushforwardSectionIso (H.baseChangeSection s)).app _).symm ≪≫
        (pushforward q).mapIso e ≪≫ (q.pushforwardSectionIso (H.baseChangeSection t)).app _⟩⟩
  · rintro ⟨h, ⟨i⟩⟩
    rw [h] at a
    exact ⟨a ≪≫ (pushforward _).mapIso i ≪≫ b.symm⟩

end CategoryTheory.IsPullback
