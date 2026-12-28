/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import QPainleve.CategoryTheory.Subobject.MapIso

/-! # Intertwining maps and intermediate subobjects -/

public noncomputable section

open CategoryTheory Limits Subobject

namespace TauCeti.SubquotientPresentation

variable {C : Type*} [Category* C] [Abelian C] {A A' X X' : C}
    {P : SubquotientPresentation A X} {Q : SubquotientPresentation A' X'}

/-- The identity on the ambient object induces the identity on the presented quotient. -/
theorem mapsTo_id (P : SubquotientPresentation A X) : P.MapsTo P (𝟙 A) (𝟙 X) :=
  mapsTo_iff.mpr ⟨𝟙 _, by simp, by simp⟩

/-- Subtracting two compatible pairs of arrows preserves compatibility. -/
theorem MapsTo.sub {f f' : A ⟶ A'} {g g' : X ⟶ X'}
    (h : P.MapsTo Q f g) (h' : P.MapsTo Q f' g') : P.MapsTo Q (f - f') (g - g') := by
  obtain ⟨u, hu, hp⟩ := mapsTo_iff.mp h
  obtain ⟨v, hv, hq⟩ := mapsTo_iff.mp h'
  exact mapsTo_iff.mpr ⟨u - v, by rw [Preadditive.sub_comp, hu, hv, Preadditive.comp_sub],
    by rw [Preadditive.sub_comp, hp, hq, Preadditive.comp_sub]⟩

/-- Two maps induce the same quotient map precisely when their difference
lowers the numerator into the denominator. -/
theorem MapsTo.mapsTo_iff_factors_sub {f f' : A ⟶ A'} {g : X ⟶ X'} (h : P.MapsTo Q f' g) :
    P.MapsTo Q f g ↔ Q.B.Factors (P.Z.arrow ≫ (f - f')) := by
  obtain ⟨v, hv, hq⟩ := mapsTo_iff.mp h
  rw [mapsTo_iff]
  constructor
  · rintro ⟨u, hu, hp⟩
    rw [Preadditive.comp_sub, ← hu, ← hv, ← Preadditive.sub_comp, Q.factors_B_iff,
      Preadditive.sub_comp, hp, hq, sub_self]
  · intro H
    let a := Q.B.factorThru _ H
    refine ⟨a ≫ ofLE _ _ Q.le + v, ?_, ?_⟩
    · rw [Preadditive.add_comp, Category.assoc, ofLE_arrow, hv]
      dsimp only [a]
      rw [factorThru_arrow, Preadditive.comp_sub, sub_add_cancel]
    · rw [Preadditive.add_comp, Category.assoc, ofLE_π, comp_zero, zero_add, hq]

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

section

variable (P Q) (e : A ≅ A') (hZ : mapIsoToOrderIso e P.Z = Q.Z)
    (hB : mapIsoToOrderIso e P.B = Q.B)

include hZ hB in
private theorem roundtrip :
    P.mapInduced Q e.hom (exists_le_of_mapIso_eq e hZ) (exists_le_of_mapIso_eq e hB) ≫
      Q.mapInduced P e.inv
        (exists_le_of_mapIso_eq e.symm (inv_eq_of_mapIso_eq e hZ))
        (exists_le_of_mapIso_eq e.symm (inv_eq_of_mapIso_eq e hB)) =
        𝟙 X := by
  rw [← mapInduced_comp]
  simp

/-- The isomorphism on subquotients induced by an isomorphism identifying
the two ends of their presenting intervals. -/
def isoInduced : X ≅ X' where
  hom := P.mapInduced Q e.hom (exists_le_of_mapIso_eq e hZ) (exists_le_of_mapIso_eq e hB)
  inv := Q.mapInduced P e.inv
      (exists_le_of_mapIso_eq e.symm (inv_eq_of_mapIso_eq e hZ))
      (exists_le_of_mapIso_eq e.symm (inv_eq_of_mapIso_eq e hB))
  hom_inv_id := roundtrip P Q e hZ hB
  inv_hom_id := roundtrip Q P e.symm (inv_eq_of_mapIso_eq e hZ) (inv_eq_of_mapIso_eq e hB)

/-- The induced isomorphism intertwines the quotient projections. -/
theorem mapsTo_isoInduced : P.MapsTo Q e.hom (P.isoInduced Q e hZ hB).hom :=
  P.mapsTo_mapInduced Q _ _ _

/-- The inverse also intertwines the presentations. -/
theorem mapsTo_isoInduced_inv : Q.MapsTo P e.inv (P.isoInduced Q e hZ hB).inv :=
  Q.mapsTo_mapInduced P _ _ _

/-- Reversing the endpoint isomorphism reverses the induced comparison. -/
@[simp] theorem isoInduced_symm :
    (P.isoInduced Q e hZ hB).symm =
      Q.isoInduced P e.symm (inv_eq_of_mapIso_eq e hZ) (inv_eq_of_mapIso_eq e hB) := by
  apply Iso.ext
  exact (P.mapsTo_isoInduced_inv Q e hZ hB).unique
    (Q.mapsTo_isoInduced P e.symm (inv_eq_of_mapIso_eq e hZ) (inv_eq_of_mapIso_eq e hB))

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
  exact (P.mapsTo_isoInduced P _ hz hb).unique P.mapsTo_id

/-- An isomorphism respecting the endpoints identifies intermediate steps
exactly when its induced isomorphism identifies the given subobjects. -/
theorem mapIso_preimage_eq_iff (S : Subobject X) (T : Subobject X') :
    mapIsoToOrderIso e (P.preimage S) = Q.preimage T ↔
      mapIsoToOrderIso (P.isoInduced Q e hZ hB) S = T := by
  rw [mapIso_eq_iff e, mapIso_eq_iff (P.isoInduced Q e hZ hB),
    P.exists_preimage_le_preimage_iff Q e.hom
      (exists_le_of_mapIso_eq e hZ)
      (exists_le_of_mapIso_eq e hB),
    Q.exists_preimage_le_preimage_iff P e.inv
      (exists_le_of_mapIso_eq e.symm (inv_eq_of_mapIso_eq e hZ))
      (exists_le_of_mapIso_eq e.symm (inv_eq_of_mapIso_eq e hB))]
  rfl

end

end TauCeti.SubquotientPresentation
