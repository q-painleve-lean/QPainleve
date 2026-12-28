/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Subobject
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient

/-! # Descent transitions on presented subquotients -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Subobject hiding pullback
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open TauCeti SubquotientPresentation
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {Δ : qcohPseudofunctor.DescentData f} {E : ∀ l, (T l).Modules}
    (P : ∀ l, SubquotientPresentation (descentComponent Δ l) (E l))
    {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j))
    (hi : Mono ((pullback p).map (P i).Z.arrow))
    (hj : Mono ((pullback q).map (P j).Z.arrow))
    (hz : SubobjectsCommute Δ (fun l ↦ (P l).Z) s)
    (hb : SubobjectsCommute Δ (fun l ↦ (P l).B) s)

/-- The ambient transition induces an isomorphism between the actual
pullbacks of the quotients whenever it identifies their two endpoints. -/
def descentSubquotientIso : (pullback p).obj (E i) ≅ (pullback q).obj (E j) :=
  ((P i).pulledPresentation p hi).isoInduced ((P j).pulledPresentation q hj)
    (descentTransitionIso Δ s)
    (by rw [pulledPresentation_Z, pulledPresentation_Z]; exact hz)
    (by rw [pulledPresentation_B, pulledPresentation_B]; exact hb)

theorem mapsTo_descentSubquotientIso :
    ((P i).pulledPresentation p hi).MapsTo ((P j).pulledPresentation q hj)
      (descentTransitionIso Δ s).hom (descentSubquotientIso P s hi hj hz hb).hom := by
  unfold descentSubquotientIso
  exact ((P i).pulledPresentation p hi).mapsTo_isoInduced
    ((P j).pulledPresentation q hj) (descentTransitionIso Δ s) _ _

/-- On the self-overlap the quotient transition is the identity. -/
@[simp] theorem descentSubquotientIso_self (s : CommSq p p (f i) (f i))
    (hZ : SubobjectsCommute Δ (fun l ↦ (P l).Z) s)
    (hB : SubobjectsCommute Δ (fun l ↦ (P l).B) s) :
    descentSubquotientIso P s hi hi hZ hB = Iso.refl _ := by
  apply Iso.ext
  have h := mapsTo_descentSubquotientIso P s hi hi hZ hB
  rw [descentTransitionIso_hom, descentTransition_self] at h
  exact h.unique ((P i).pulledPresentation p hi).mapsTo_id

/-- Reversing the overlap inverts its quotient transition. -/
@[simp] theorem descentSubquotientIso_symm :
    (descentSubquotientIso P s hi hj hz hb).symm =
      descentSubquotientIso P s.flip hj hi (SubobjectsCommute.flip Δ _ hz)
        (SubobjectsCommute.flip Δ _ hb) := by
  apply Iso.ext
  have h := ((P i).pulledPresentation p hi).mapsTo_isoInduced_inv
    ((P j).pulledPresentation q hj) (descentTransitionIso Δ s)
    (by rw [pulledPresentation_Z, pulledPresentation_Z]; exact hz)
    (by rw [pulledPresentation_B, pulledPresentation_B]; exact hb)
  rw [descentTransitionIso_inv] at h
  exact h.unique (mapsTo_descentSubquotientIso P s.flip hj hi _ _)

/-- The two quotient transitions through an intermediate chart give the
direct transition on a triple overlap. -/
theorem descentSubquotientIso_trans {k : J} {r : R ⟶ T k}
    (t : CommSq q r (f j) (f k)) (hk : Mono ((pullback r).map (P k).Z.arrow))
    (hz' : SubobjectsCommute Δ (fun l ↦ (P l).Z) t)
    (hb' : SubobjectsCommute Δ (fun l ↦ (P l).B) t) :
    descentSubquotientIso P s hi hj hz hb ≪≫ descentSubquotientIso P t hj hk hz' hb' =
      descentSubquotientIso P (show CommSq p r (f i) (f k) from ⟨s.w.trans t.w⟩) hi hk
        (SubobjectsCommute.trans Δ _ hz hz') (SubobjectsCommute.trans Δ _ hb hb') := by
  apply Iso.ext
  have h := (mapsTo_descentSubquotientIso P s hi hj hz hb).comp
    (mapsTo_descentSubquotientIso P t hj hk hz' hb')
  rw [descentTransitionIso_hom, descentTransitionIso_hom, descentTransition_comp] at h
  exact h.unique (mapsTo_descentSubquotientIso P _ hi hk _ _)

/-- On any overlap, agreement of intermediate steps in the ambient
objects is equivalent to agreement of the subobjects on the quotients. -/
theorem subobjectsCommute_preimage_iff (U : ∀ l, Subobject (E l)) :
    SubobjectsCommute Δ (fun l ↦ (P l).preimage (U l)) s ↔
      mapIsoToOrderIso (descentSubquotientIso P s hi hj hz hb)
        (pulled p (U i)) = pulled q (U j) := by
  unfold SubobjectsCommute descentSubquotientIso
  rw [pulled_preimage p (P i) hi, pulled_preimage q (P j) hj]
  exact ((P i).pulledPresentation p hi).mapIso_preimage_eq_iff
    ((P j).pulledPresentation q hj) (descentTransitionIso Δ s) _ _ _ _

end AlgebraicGeometry.Scheme.Modules
