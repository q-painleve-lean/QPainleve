/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Section
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Equivalence
import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Line

/-! # Base change of the reconstruction equivalence -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g)

include H in
/-- The intrinsic conditions defining the graph groupoid are preserved
by arbitrary base change. Only the support has to be affine over the base. -/
theorem graphLineProperty_pullback {M : Core X.Modules} (h : f.graphLineProperty M) :
    q.graphLineProperty ((pullback p).core.obj M) := by
  obtain ⟨s, hs, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed M).mp h
  have ht : IsClosedImmersion (H.baseChangeSection s).section_ :=
    MorphismProperty.of_isPullback (H.isPullback_baseChangeSection s).flip hs
  exact (q.graphLineProperty_iff_exists_closed _).mpr
    ⟨H.baseChangeSection s, ht, (InvertibleSheaf.pullback g).obj L,
      ⟨(pullback p).mapIso e ≪≫ (H.isPullback_baseChangeSection s).flip.pushforwardLineIso.app L⟩⟩

/-- Pull back a sheaf in the graph groupoid without choosing any presentation. -/
@[expose] def graphLinePullback :
    f.graphLineProperty.FullSubcategory ⥤ q.graphLineProperty.FullSubcategory :=
  q.graphLineProperty.lift (f.graphLineProperty.ι ⋙ (pullback p).core)
    (fun M ↦ H.graphLineProperty_pullback M.property)

@[simp] theorem graphLinePullback_obj_obj (M : f.graphLineProperty.FullSubcategory) :
    (H.graphLinePullback.obj M).obj = (pullback p).core.obj M.obj := rfl

@[simp] theorem graphLinePullback_map_hom {M N : f.graphLineProperty.FullSubcategory}
    (a : M ⟶ N) :
    (H.graphLinePullback.map a).hom = (pullback p).core.map a.hom := rfl

/-- The scheme-theoretic support of a graph line commutes with arbitrary
pullback, with no flatness hypothesis on the change of base. -/
@[simp] theorem graphLineIdeal_pullback (M : f.graphLineProperty.FullSubcategory) :
    q.graphLineIdeal (H.graphLinePullback.obj M) = (f.graphLineIdeal M).comap p := by
  obtain ⟨hQ, hM, -⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  obtain ⟨hR, hN, -⟩ := (q.graphLineProperty_iff _).mp
    (H.graphLinePullback.obj M).property
  rw [f.graphLineIdeal_eq M hM, q.graphLineIdeal_eq _ hN]
  obtain ⟨s, hs, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed M.obj).mp M.property
  have ht : IsClosedImmersion (H.baseChangeSection s).section_ :=
    MorphismProperty.of_isPullback (H.isPullback_baseChangeSection s).flip hs
  have := isFiniteType_of_finite_sections M.obj.of fun U hU ↦ hM ⟨U, hU⟩
  let e' := (pullback p).mapIso e ≪≫
    (H.isPullback_baseChangeSection s).flip.pushforwardLineIso.app L
  exact ((H.baseChangeSection s).section_.annihilator_eq_ker_of_iso_pushforward_line
    ((InvertibleSheaf.pullback g).obj L) hN
    (eqToIso (congrArg Core.of (H.graphLinePullback_obj_obj M)) ≪≫ e')).trans
      (M.obj.of.comap_annihilator_eq_ker_of_iso_pushforward_line p
        (H.baseChangeSection s).section_ ((InvertibleSheaf.pullback g).obj L) e').symm

variable [IsSeparated f] [IsSeparated q]

/-- Compatibility in the forward direction, as a square of functors. -/
@[instance_reducible] def graphLineSquare :
    CatCommSq f.graphLineEquiv.functor H.sectionLinePullback
      H.graphLinePullback q.graphLineEquiv.functor where
  iso := (q.graphLineProperty.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerRight f.graphLineEquivCompιIso (pullback p).core ≪≫
      H.graphLineIso ≪≫ Functor.isoWhiskerLeft H.sectionLinePullback
        q.graphLineEquivCompιIso.symm)

/-- Forgetting the intrinsic conditions recovers the original comparison
on the underlying sheaves. -/
theorem graphLineSquare_hom_app (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    letI := H.graphLineSquare
    ((CatCommSq.iso f.graphLineEquiv.functor H.sectionLinePullback
      H.graphLinePullback q.graphLineEquiv.functor).hom.app x).hom =
      (pullback p).core.map (f.graphLineEquivCompιIso.hom.app x) ≫
        H.graphLineIso.hom.app x ≫ q.graphLineEquivCompιIso.inv.app
          (H.sectionLinePullback.obj x) := by
  rfl

/-- Both projections of the reconstruction are natural for arbitrary
base change. This comparison uses the unit and counit of reconstruction. -/
def graphLineInverseIso :
    f.graphLineEquiv.inverse ⋙ H.sectionLinePullback ≅
      H.graphLinePullback ⋙ q.graphLineEquiv.inverse :=
  letI := CatCommSq.hInv f.graphLineEquiv _ _ q.graphLineEquiv H.graphLineSquare
  CatCommSq.iso _ _ _ _

theorem graphLineInverseIso_hom_app (M : f.graphLineProperty.FullSubcategory) :
    letI := H.graphLineSquare
    H.graphLineInverseIso.hom.app M =
      q.graphLineEquiv.unitIso.hom.app (H.sectionLinePullback.obj
        (f.graphLineEquiv.inverse.obj M)) ≫
      q.graphLineEquiv.inverse.map
        ((CatCommSq.iso f.graphLineEquiv.functor H.sectionLinePullback
          H.graphLinePullback q.graphLineEquiv.functor).inv.app
            (f.graphLineEquiv.inverse.obj M)) ≫
      q.graphLineEquiv.inverse.map (H.graphLinePullback.map
        (f.graphLineEquiv.counitIso.hom.app M)) := by
  simp [graphLineInverseIso]

theorem graphLineInverseIso_inv_app (M : f.graphLineProperty.FullSubcategory) :
    letI := H.graphLineSquare
    H.graphLineInverseIso.inv.app M =
      q.graphLineEquiv.inverse.map (H.graphLinePullback.map
        (f.graphLineEquiv.counitIso.inv.app M)) ≫
      q.graphLineEquiv.inverse.map
        ((CatCommSq.iso f.graphLineEquiv.functor H.sectionLinePullback
          H.graphLinePullback q.graphLineEquiv.functor).hom.app
            (f.graphLineEquiv.inverse.obj M)) ≫
      q.graphLineEquiv.unitIso.inv.app (H.sectionLinePullback.obj
        (f.graphLineEquiv.inverse.obj M)) := by
  simp [graphLineInverseIso]

/-- Reconstructing the section after pullback gives precisely the
transport of the reconstructed section. -/
@[simp] theorem graphLineEquiv_inverse_section (M : f.graphLineProperty.FullSubcategory) :
    (q.graphLineEquiv.inverse.obj (H.graphLinePullback.obj M)).1.as =
      H.baseChangeSection (f.graphLineEquiv.inverse.obj M).1.as :=
  Discrete.eq_of_hom (H.graphLineInverseIso.inv.app M).1

/-- Naturality on the second coordinate is an isomorphism of line bundles,
with the comparison on the original pair as its component. -/
def graphLineInverseSndIso :
    f.graphLineEquiv.inverse ⋙ CategoryTheory.Prod.snd _ _ ⋙ (InvertibleSheaf.pullback g).core ≅
      H.graphLinePullback ⋙ q.graphLineEquiv.inverse ⋙ CategoryTheory.Prod.snd _ _ :=
  Functor.isoWhiskerRight H.graphLineInverseIso (CategoryTheory.Prod.snd _ _)

@[simp] theorem graphLineInverseSndIso_hom_app (M : f.graphLineProperty.FullSubcategory) :
    H.graphLineInverseSndIso.hom.app M = (H.graphLineInverseIso.hom.app M).2 := by rfl

@[simp] theorem graphLineInverseSndIso_inv_app (M : f.graphLineProperty.FullSubcategory) :
    H.graphLineInverseSndIso.inv.app M = (H.graphLineInverseIso.inv.app M).2 := by rfl

end CategoryTheory.IsPullback
