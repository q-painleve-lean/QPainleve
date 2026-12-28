/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
public import QPainleve.AlgebraicGeometry.IdealSheaf.SectionIntersection

/-! # The coincidence ideal of two graph sheaves -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The ideal cutting out coincidence of the two points in the base.
Project the scheme-theoretic intersection of the supports. -/
def graphCoincidenceIdeal (M N : f.graphLineProperty.FullSubcategory) : S.IdealSheafData :=
  (f.graphLineIdeal M ⊔ f.graphLineIdeal N).map f

theorem graphCoincidenceIdeal_def (M N : f.graphLineProperty.FullSubcategory) :
    f.graphCoincidenceIdeal M N = (f.graphLineIdeal M ⊔ f.graphLineIdeal N).map f := by rfl

theorem graphCoincidenceIdeal_comm (M N : f.graphLineProperty.FullSubcategory) :
    f.graphCoincidenceIdeal M N = f.graphCoincidenceIdeal N M := by
  rw [graphCoincidenceIdeal_def, graphCoincidenceIdeal_def, sup_comm]

theorem exists_closed_section_graphLineIdeal (M : f.graphLineProperty.FullSubcategory) :
    ∃ s : SplitEpi f, IsClosedImmersion s.section_ ∧ f.graphLineIdeal M = s.section_.ker := by
  obtain ⟨hQ, hM, hA, hL⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  obtain ⟨s, hs, he, -⟩ := f.exists_section_of_invertible_pushforward M.obj.of hM hL
  exact ⟨s, hs, (f.graphLineIdeal_eq M hM).trans he.symm⟩

@[simp] theorem graphCoincidenceIdeal_self (M : f.graphLineProperty.FullSubcategory) :
    f.graphCoincidenceIdeal M M = ⊥ := by
  obtain ⟨s, hs, he⟩ := f.exists_closed_section_graphLineIdeal M
  rw [graphCoincidenceIdeal_def, he, sup_idem, ← Scheme.IdealSheafData.map_bot,
    ← Scheme.IdealSheafData.map_comp, s.id, Scheme.IdealSheafData.map_id]

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) (M N : f.graphLineProperty.FullSubcategory)

/-- The scheme-theoretic support of a graph line commutes with arbitrary
pullback, with no flatness hypothesis on the change of base. -/
@[simp] theorem graphLineIdeal_pullback :
    q.graphLineIdeal (H.graphLinePullback.obj M) = (f.graphLineIdeal M).comap p := by
  obtain ⟨hQ, hM, -⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  obtain ⟨hR, hN, -⟩ := (q.graphLineProperty_iff _).mp
    (H.graphLinePullback.obj M).property
  rw [f.graphLineIdeal_eq M hM, q.graphLineIdeal_eq _ hN]
  obtain ⟨s, hs, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed M.obj).mp M.property
  have ht : IsClosedImmersion (H.baseChangeSection s).section_ :=
    MorphismProperty.of_isPullback (H.isPullback_baseChangeSection s).flip hs
  rw [s.section_.annihilator_eq_ker_of_iso_pushforward_line L hM e,
    (H.baseChangeSection s).section_.annihilator_eq_ker_of_iso_pushforward_line
      ((InvertibleSheaf.pullback g).obj L) hN (eqToIso (congrArg Core.of
        (H.graphLinePullback_obj_obj M)) ≪≫ (pullback p).mapIso e ≪≫
          (H.isPullback_baseChangeSection s).flip.pushforwardLineIso.app L)]
  exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback s.section_
    (H.isPullback_baseChangeSection s)

/-- The closed coincidence locus, including its nilpotent structure, is
universal even though scheme-theoretic images need not commute with pullback. -/
@[simp] theorem graphCoincidenceIdeal_pullback :
    q.graphCoincidenceIdeal (H.graphLinePullback.obj M) (H.graphLinePullback.obj N) =
      (f.graphCoincidenceIdeal M N).comap g := by
  obtain ⟨t, ht, he⟩ := f.exists_closed_section_graphLineIdeal N
  rw [q.graphCoincidenceIdeal_def, f.graphCoincidenceIdeal_def, graphLineIdeal_pullback,
    graphLineIdeal_pullback, he, ← H.ker_eq_comap_of_comp_eq_id t.id (H.baseChangeSection t).id
      (H.baseChangeSection_fst t)]
  exact t.map_sup_ker_baseChange H _

end CategoryTheory.IsPullback
