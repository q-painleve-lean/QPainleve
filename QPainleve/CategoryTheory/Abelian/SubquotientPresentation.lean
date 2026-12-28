/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.Subobject.Image

/-! # Intertwining maps and intermediate subobjects -/

public noncomputable section

open CategoryTheory Limits Subobject

namespace TauCeti.SubquotientPresentation

variable {C : Type*} [Category* C] [Abelian C] {A A' X X' : C}
    {P : SubquotientPresentation A X} {Q : SubquotientPresentation A' X'}

/-- A fixed ambient map induces at most one map of the given quotients. -/
theorem MapsTo.unique {f : A ⟶ A'} {g g' : X ⟶ X'}
    (h : P.MapsTo Q f g) (h' : P.MapsTo Q f g') : g = g' :=
  h.mapInduced_eq.symm.trans h'.mapInduced_eq

/-- Composition along a sequence of maps between ambient objects. -/
theorem MapsTo.comp {A'' X'' : C} {R : SubquotientPresentation A'' X''}
    {f : A ⟶ A'} {f' : A' ⟶ A''} {g : X ⟶ X'} {g' : X' ⟶ X''}
    (h : P.MapsTo Q f g) (h' : Q.MapsTo R f' g') : P.MapsTo R (f ≫ f') (g ≫ g') := by
  obtain ⟨a, ha, hp⟩ := mapsTo_iff.mp h
  obtain ⟨a', ha', hp'⟩ := mapsTo_iff.mp h'
  exact mapsTo_iff.mpr ⟨a ≫ a', by rw [Category.assoc, ha', ← Category.assoc, ha,
    Category.assoc], by rw [Category.assoc, hp', ← Category.assoc, hp, Category.assoc]⟩

/-- The factorisation test for a map of presented subquotients can be performed
in the ambient objects. -/
theorem MapsTo.factors_preimage_iff {f : A ⟶ A'} {g : X ⟶ X'} (h : P.MapsTo Q f g)
    (S : Subobject X) (T : Subobject X') :
    (Q.preimage T).Factors ((P.preimage S).arrow ≫ f) ↔ T.Factors (S.arrow ≫ g) := by
  obtain ⟨hZ, hB, rfl⟩ := mapsTo_iff_mapInduced.mp h
  have e := P.exists_preimage_le_preimage_iff Q f hZ hB S T
  exact ⟨fun a ↦ factors_of_exists_le (e.mp (exists_le_of_factors a)),
    fun a ↦ factors_of_exists_le (e.mpr (exists_le_of_factors a))⟩

/-- Projecting an intermediate step and taking its preimage recovers that step. -/
theorem preimage_imageSubobject_ofLE (P : SubquotientPresentation A X)
    {S : Subobject A} (hB : P.B ≤ S) (hZ : S ≤ P.Z) :
    P.preimage (imageSubobject (ofLE S P.Z hZ ≫ P.π)) = S := by
  obtain ⟨K, rfl⟩ : ∃ K, P.preimage K = S := ⟨_, P.preimage_image hB hZ⟩
  rw [← P.preimageπ_arrow, imageSubobject_comp_eq_of_epi, imageSubobject_mono, mk_arrow]

section

variable (P Q) (e : A ≅ A') (hZ : mapIsoToOrderIso e P.Z = Q.Z)
    (hB : mapIsoToOrderIso e P.B = Q.B)

private theorem exists_le {S : Subobject A} {T : Subobject A'}
    (h : mapIsoToOrderIso e S = T) : (Subobject.exists e.hom).obj S ≤ T := by
  rw [exists_iso_map]
  exact h.le

omit [Abelian C] in
private theorem inv_eq {S : Subobject A} {T : Subobject A'}
    (h : mapIsoToOrderIso e S = T) : mapIsoToOrderIso e.symm T = S :=
  (mapIsoToOrderIso e).symm_apply_eq.mpr h.symm

include hZ hB in
private theorem roundtrip :
    P.mapInduced Q e.hom (exists_le e hZ) (exists_le e hB) ≫
      Q.mapInduced P e.inv (exists_le e.symm (inv_eq e hZ)) (exists_le e.symm (inv_eq e hB)) =
        𝟙 X := by
  rw [← mapInduced_comp]
  simp

/-- The isomorphism on subquotients induced by an isomorphism identifying
the two ends of their presenting intervals. -/
def isoInduced : X ≅ X' where
  hom := P.mapInduced Q e.hom (exists_le e hZ) (exists_le e hB)
  inv := Q.mapInduced P e.inv (exists_le e.symm (inv_eq e hZ)) (exists_le e.symm (inv_eq e hB))
  hom_inv_id := roundtrip P Q e hZ hB
  inv_hom_id := roundtrip Q P e.symm (inv_eq e hZ) (inv_eq e hB)

/-- The induced isomorphism intertwines the quotient projections. -/
theorem mapsTo_isoInduced : P.MapsTo Q e.hom (P.isoInduced Q e hZ hB).hom :=
  P.mapsTo_mapInduced Q _ _ _

/-- The inverse also intertwines the presentations. -/
theorem mapsTo_isoInduced_inv : Q.MapsTo P e.inv (P.isoInduced Q e hZ hB).inv :=
  Q.mapsTo_mapInduced P _ _ _

/-- Isomorphisms of presenting intervals act functorially on quotients. -/
theorem isoInduced_trans {A'' X'' : C} (R : SubquotientPresentation A'' X'')
    (e' : A' ≅ A'') (hZ' : mapIsoToOrderIso e' Q.Z = R.Z)
    (hB' : mapIsoToOrderIso e' Q.B = R.B)
    (hz : mapIsoToOrderIso (e ≪≫ e') P.Z = R.Z :=
      (Subobject.map_comp e.hom e'.hom P.Z).trans ((congrArg (mapIsoToOrderIso e') hZ).trans hZ'))
    (hb : mapIsoToOrderIso (e ≪≫ e') P.B = R.B :=
      (Subobject.map_comp e.hom e'.hom P.B).trans ((congrArg (mapIsoToOrderIso e') hB).trans hB')) :
    P.isoInduced Q e hZ hB ≪≫ Q.isoInduced R e' hZ' hB' =
      P.isoInduced R (e ≪≫ e') hz hb := by
  apply Iso.ext
  exact ((P.mapsTo_isoInduced Q e hZ hB).comp
    (Q.mapsTo_isoInduced R e' hZ' hB')).unique (P.mapsTo_isoInduced R _ hz hb)

@[simp] theorem isoInduced_refl (hz : mapIsoToOrderIso (Iso.refl A) P.Z = P.Z :=
    Subobject.map_id P.Z) (hb : mapIsoToOrderIso (Iso.refl A) P.B = P.B := Subobject.map_id P.B) :
    P.isoInduced P (Iso.refl A) hz hb = Iso.refl X := by
  apply Iso.ext
  exact (P.mapsTo_isoInduced P _ hz hb).unique
    (mapsTo_iff.mpr ⟨𝟙 _, by simp, by simp⟩)

private theorem mapIso_eq_iff {D D' : C} (a : D ≅ D') {U : Subobject D} {V : Subobject D'} :
    mapIsoToOrderIso a U = V ↔ (Subobject.exists a.hom).obj U ≤ V ∧
      (Subobject.exists a.inv).obj V ≤ U := by
  rw [exists_iso_map, exists_iso_map]
  exact le_antisymm_iff.trans (and_congr_right fun _ ↦
    (mapIsoToOrderIso a).symm_apply_le.symm)

/-- An isomorphism respecting the endpoints identifies intermediate steps
exactly when its induced isomorphism identifies the given subobjects. -/
theorem mapIso_preimage_eq_iff (S : Subobject X) (T : Subobject X') :
    mapIsoToOrderIso e (P.preimage S) = Q.preimage T ↔
      mapIsoToOrderIso (P.isoInduced Q e hZ hB) S = T := by
  rw [mapIso_eq_iff e, mapIso_eq_iff (P.isoInduced Q e hZ hB),
    P.exists_preimage_le_preimage_iff Q e.hom (exists_le e hZ) (exists_le e hB),
    Q.exists_preimage_le_preimage_iff P e.inv (exists_le e.symm (inv_eq e hZ))
      (exists_le e.symm (inv_eq e hB))]
  rfl

end

end TauCeti.SubquotientPresentation
