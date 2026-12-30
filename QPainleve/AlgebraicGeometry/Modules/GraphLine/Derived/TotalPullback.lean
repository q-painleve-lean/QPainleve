/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.FlatBaseChange
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Ideal
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Equivalence
import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Comparison
import QPainleve.AlgebraicGeometry.Modules.GraphLine.Flat
import TauCeti.CategoryTheory.Functor.Basic

/-! # Arbitrary base change of derived graph lines in flat families -/

public noncomputable section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace CategoryTheory.IsPullback

variable {X Y S T : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (H : IsPullback p q f g) [Flat f] (n : ℤ)

include H in
/-- Graph lines are acyclic for pullback along a change of base in a flat family. -/
theorem isIso_derivedPullbackSingleHom_app_of_graphLineProperty
    {M : Core X.Modules} (h : f.graphLineProperty M) :
    IsIso ((p.derivedPullbackSingleHom n).app M.of) := by
  obtain ⟨hQ, -⟩ := (f.graphLineProperty_iff M).mp h
  exact H.isIso_derivedPullbackSingleHom_app_of_isFlatOver M.of h.isFlatOver n

/-- On the full groupoid of graph lines in degree `n`, the ambient derived
pullback is the ordinary pullback of the coefficient placed in degree `n`. -/
def derivedPullbackGraphLineIso :
    (f.graphLineProperty.singleCore n).ι ⋙ Core.inclusion _ ⋙ p.derivedPullback ≅
      (f.graphLineProperty.singleCore n).ι ⋙ Core.inclusion _ ⋙ homologyFunctor X.Modules n ⋙
        pullback p ⋙ singleFunctor Y.Modules n :=
  f.graphLineProperty.singleCoreComparisonIso n (p.derivedPullbackSingleHom n)
    (fun _ ↦ H.isIso_derivedPullbackSingleHom_app_of_graphLineProperty n)

variable (K : (f.graphLineProperty.singleCore n).FullSubcategory)

@[simp] theorem derivedPullbackGraphLineIso_hom_app :
    (H.derivedPullbackGraphLineIso n).hom.app K =
      p.derivedPullback.map (isoSingleFunctorHomology K.obj.of n).hom ≫
        (p.derivedPullbackSingleHom n).app ((homologyFunctor X.Modules n).obj K.obj.of) :=
  ObjectProperty.singleCoreComparisonIso_hom_app _ _ _ _ _

@[simp] theorem derivedPullbackGraphLineIso_inv_app :
    (H.derivedPullbackGraphLineIso n).inv.app K =
      have : IsIso ((p.derivedPullbackSingleHom n).app ((homologyFunctor X.Modules n).obj
          K.obj.of)) :=
        H.isIso_derivedPullbackSingleHom_app_of_graphLineProperty n
          (((f.graphLineProperty.singleCore_iff n K.obj).mp K.property).2)
      inv ((p.derivedPullbackSingleHom n).app ((homologyFunctor X.Modules n).obj K.obj.of)) ≫
        p.derivedPullback.map (isoSingleFunctorHomology K.obj.of n).inv :=
  ObjectProperty.singleCoreComparisonIso_inv_app _ _ _ _ _

/-- Reconstructing the coefficient by cohomology commutes with arbitrary
base change. This comparison is natural on the groupoid, including automorphisms. -/
def derivedPullbackGraphLineHomologyIso :
    (f.graphLineProperty.singleCore n).ι ⋙ Core.inclusion _ ⋙ p.derivedPullback ⋙
      homologyFunctor Y.Modules n ≅
    (f.graphLineProperty.singleCore n).ι ⋙ Core.inclusion _ ⋙ homologyFunctor X.Modules n ⋙
      pullback p :=
  Functor.isoWhiskerRight (H.derivedPullbackGraphLineIso n) (homologyFunctor Y.Modules n) ≪≫
    Functor.isoWhiskerLeft ((f.graphLineProperty.singleCore n).ι ⋙ Core.inclusion _ ⋙
      homologyFunctor X.Modules n ⋙ pullback p) (singleFunctorCompHomologyFunctorIso Y.Modules n)

@[simp] theorem derivedPullbackGraphLineHomologyIso_hom_app :
    (H.derivedPullbackGraphLineHomologyIso n).hom.app K =
      (homologyFunctor Y.Modules n).map ((H.derivedPullbackGraphLineIso n).hom.app K) ≫
        (singleFunctorCompHomologyFunctorIso Y.Modules n).hom.app
          ((pullback p).obj ((homologyFunctor X.Modules n).obj K.obj.of)) := by rfl

@[simp] theorem derivedPullbackGraphLineHomologyIso_inv_app :
    (H.derivedPullbackGraphLineHomologyIso n).inv.app K =
      (singleFunctorCompHomologyFunctorIso Y.Modules n).inv.app
          ((pullback p).obj ((homologyFunctor X.Modules n).obj K.obj.of)) ≫
        (homologyFunctor Y.Modules n).map ((H.derivedPullbackGraphLineIso n).inv.app K) := by rfl

include H in
/-- The ideal reconstructed from any model of the derived pullback is
the scheme-theoretic inverse image of the original graph ideal. -/
theorem graphLineIdeal_eq_comap_of_iso_derivedPullback
    (L : (q.graphLineProperty.singleCore n).FullSubcategory)
    (e : L.obj.of ≅ p.derivedPullback.obj K.obj.of) :
    q.graphLineIdeal ((q.graphLineProperty.singleCoreEquiv n).functor.obj L) =
      (f.graphLineIdeal ((f.graphLineProperty.singleCoreEquiv n).functor.obj K)).comap p := by
  rw [← H.graphLineIdeal_pullback]
  apply Scheme.Hom.graphLineIdeal_congr
  rw [ObjectProperty.singleCoreEquiv_functor_obj_obj, graphLinePullback_obj_obj,
    ObjectProperty.singleCoreEquiv_functor_obj_obj]
  exact (homologyFunctor Y.Modules n).mapIso e ≪≫ (H.derivedPullbackGraphLineHomologyIso n).app K

include H in
/-- Derived pullback preserves the single-degree graph-line condition under
arbitrary base change of a flat family, even for a nonseparated family. -/
theorem singleCore_graphLineProperty_derivedPullback
    {A : Core (DerivedCategory X.Modules)} (h : f.graphLineProperty.singleCore n A) :
    q.graphLineProperty.singleCore n (p.derivedPullback.core.obj A) := by
  have ha := ((f.graphLineProperty.singleCore_iff n A).mp h).2
  exact (q.graphLineProperty.singleCore_iff_exists n _).mpr
    ⟨_, H.graphLineProperty_pullback ha, ⟨(H.derivedPullbackGraphLineIso n).app ⟨A, h⟩⟩⟩

include H in
/-- Test the derived pullback against a proposed section by the original graph
ideal. The coefficient is the pullback of the direct image of the cohomology. -/
theorem graphLineIdeal_le_ker_iff_iso_derivedPullback (t : SplitEpi q) :
    f.graphLineIdeal ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) ≤
        (t.section_ ≫ p).ker ↔
      Nonempty (p.derivedPullback.obj K.obj.of ≅
        (singleFunctor Y.Modules n).obj ((pushforward t.section_).obj
          ((pullback g).obj ((pushforward f).obj
            ((homologyFunctor X.Modules n).obj K.obj.of))))) := by
  rw [H.graphLineIdeal_le_ker_iff_iso_pushforward, ObjectProperty.singleCoreEquiv_functor_obj_obj]
  exact ((Functor.FullyFaithful.ofFullyFaithful
    (singleFunctor Y.Modules n)).nonempty_iso_obj_iff).symm.trans
      (Iso.isoCongrLeft ((H.derivedPullbackGraphLineIso n).app K).symm).nonempty_congr

include H in
/-- The section supporting the derived pullback is unique even on a
nonreduced base. No closedness assumption on the candidate section is needed. -/
theorem existsUnique_section_iso_derivedPullback :
    ∃! t : SplitEpi q,
      Nonempty (p.derivedPullback.obj K.obj.of ≅
        (singleFunctor Y.Modules n).obj ((pushforward t.section_).obj
          ((pullback g).obj ((pushforward f).obj
            ((homologyFunctor X.Modules n).obj K.obj.of))))) := by
  simp only [← H.graphLineIdeal_le_ker_iff_iso_derivedPullback n K]
  exact H.existsUnique_section_graphLineIdeal _

include H in
/-- For a separated family the section computed after base change is precisely
the pullback of the reconstructed section. -/
theorem nonempty_iso_derivedPullback_iff_eq_baseChangeSection [IsSeparated f] (t : SplitEpi q) :
    Nonempty (p.derivedPullback.obj K.obj.of ≅
      (singleFunctor Y.Modules n).obj ((pushforward t.section_).obj
        ((pullback g).obj ((pushforward f).obj ((homologyFunctor X.Modules n).obj K.obj.of))))) ↔
      t = H.baseChangeSection ((f.derivedGraphLineEquiv n).inverse.obj K).1.as := by
  have (s : SplitEpi f) : IsClosedImmersion s.section_ :=
    s.section_.isClosedImmersion_of_comp_eq_id s.id
  rw [← H.graphLineIdeal_le_ker_iff_iso_derivedPullback,
    ← f.derivedGraphLineEquiv_inverse_ker, H.ker_section_le_ker_iff_eq]

end CategoryTheory.IsPullback
