/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Composition
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-!
# Simultaneous blowup along disjoint boundary centers

An ordered tower at pairwise disjoint Cartier centers in a fixed closed
boundary is the blowup of the product of their ambient ideals. At each step
disjointness identifies the ideal on the transformed boundary with the full
inverse image of the corresponding original ideal. The two-center composition
formula therefore applies with trivial residual Cartier factor.

The universal property gives uniqueness of comparison maps over the ambient
scheme. This applies to reordering the disjoint centers, changing the ambient
scheme by an isomorphism, and restricting to charts. The strict boundary comparison follows from
`eq_comp_boundaryι_of_comp_toBase_eq`, which also covers repeated target centers.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.BlowupTower

universe u

variable {D X : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i] {n : ℕ}
  (J : Fin n → {K : D.IdealSheafData // K.IsEffectiveCartier})
  (hd : Pairwise fun a b ↦ Disjoint ((J a).val.support : Set D) ((J b).val.support : Set D))

local notation "A" => alongBoundary i J

include hd

/-- The ordered boundary blowups at disjoint centers give one blowup along the
product of their ambient ideals, compatibly with the projection. -/
theorem exists_iso_alongBoundary_blowup_prod :
    ∃ e : A.1 ≅ (∏ a, (J a).val.map i).blowup,
      e.hom ≫ (∏ a, (J a).val.map i).blowupToBase = A.2.toTower.toBase := by
  induction n with
  | zero =>
    let K := ∏ a, (J a).val.map i
    have hc : K.IsEffectiveCartier := by
      simp only [K, Finset.univ_eq_empty, Finset.prod_empty, one_eq_top]
      exact isEffectiveCartier_top X
    have := hc.isIso_blowupToBase
    rw [alongBoundary_zero, WithBoundary.toTower_nil, toBase_nil]
    exact ⟨(asIso K.blowupToBase).symm, (asIso K.blowupToBase).inv_hom_id⟩
  | succ n ih =>
    let L : Fin n → {K : D.IdealSheafData // K.IsEffectiveCartier} := Fin.init J
    let B := alongBoundary i L
    let P := ∏ a, (L a).val.map i
    let K := (J (Fin.last n)).val
    let C := K.map B.2.boundaryι
    obtain ⟨e, he⟩ := ih L (hd.comp_of_injective (Fin.castSucc_injective _))
    have hC : C = ((K.map i).comap P.blowupToBase).comap e.hom := by
      rw [← comap_comp, he]
      exact (comap_map_toBase_alongBoundary L K
        (fun j ↦ hd (Fin.castSucc_ne_last j))).symm
    let a := blowupIso e hC
    have hK : (K.map i).comap P.blowupToBase =
        (⊤ : P.blowup.IdealSheafData) * ((K.map i).comap P.blowupToBase) := by
      rw [← one_eq_top, one_mul]
    change e.hom ≫ P.blowupToBase = B.2.toTower.toBase at he
    let b := blowupCompIso (isEffectiveCartier_top _) hK
    rw [alongBoundary_succ i, WithBoundary.toTower_snoc, toBase_snoc,
      Fin.prod_univ_castSucc]
    refine ⟨a ≪≫ b, ?_⟩
    change (a.hom ≫ b.hom) ≫ (P * K.map i).blowupToBase = C.blowupToBase ≫ B.2.toTower.toBase
    rw [Category.assoc, blowupCompIso_hom,
      blowupCompHom_blowupToBase, ← Category.assoc, blowupIso_hom_blowupToBase,
      Category.assoc, he]

/-- The total transform of the product of disjoint center ideals is Cartier. -/
theorem isEffectiveCartier_comap_prod_toBase_alongBoundary :
    ((∏ a, (J a).val.map i).comap A.2.toTower.toBase).IsEffectiveCartier := by
  obtain ⟨e, he⟩ := exists_iso_alongBoundary_blowup_prod i J hd
  rw [← he, comap_comp]
  exact ((∏ a, (J a).val.map i).isEffectiveCartier_comap_blowupToBase).comap e.hom

/-- Universal property of the ordered blowup of disjoint boundary centers.
It suffices to make the individual ambient ideals Cartier. -/
theorem existsUnique_comp_toBase_alongBoundary {Z : Scheme.{u}} (p : Z ⟶ X)
    (hc : ∀ a, (((J a).val.map i).comap p).IsEffectiveCartier) :
    ∃! q : Z ⟶ A.1, q ≫ A.2.toTower.toBase = p := by
  let I := ∏ a, (J a).val.map i
  have hp : (I.comap p).IsEffectiveCartier := by
    rw [comap_prod, isEffectiveCartier_prod_iff]
    exact fun a _ ↦ hc a
  obtain ⟨e, he⟩ := exists_iso_alongBoundary_blowup_prod i J hd
  refine (e.homToEquiv.existsUnique_congr ?_).mpr
    (I.existsUnique_comp_blowupToBase_eq_of_isEffectiveCartier hp)
  intro q
  rw [Iso.homToEquiv_apply, Category.assoc, he]

variable {X' D' : Scheme.{u}}
    (i' : D' ⟶ X') [IsClosedImmersion i'] {m : ℕ}
    (K : Fin m → {B : D'.IdealSheafData // B.IsEffectiveCartier})
    (hk : Pairwise fun a b ↦ Disjoint ((K a).val.support : Set D') ((K b).val.support : Set D'))

include hk

/-- A map pulling back the product of center ideals to the source product
has a unique lift over the ambient schemes. -/
theorem existsUnique_map_alongBoundary_of_prod_eq (e : X ⟶ X')
    (he : (∏ a, (J a).val.map i) = (∏ b, (K b).val.map i').comap e) :
    ∃! g : A.1 ⟶ (alongBoundary i' K).1,
      g ≫ (alongBoundary i' K).2.toTower.toBase = A.2.toTower.toBase ≫ e := by
  apply existsUnique_comp_toBase_alongBoundary i' K hk
  have hh := isEffectiveCartier_comap_prod_toBase_alongBoundary i J hd
  rw [he, ← comap_comp, comap_prod, isEffectiveCartier_prod_iff] at hh
  exact fun b ↦ hh b (Finset.mem_univ _)

/-- An isomorphism matching the two products lifts uniquely. In particular
the disjoint towers compare canonically under permutations of their labels. -/
theorem existsUnique_iso_alongBoundary_of_prod_eq
    (e : X ≅ X')
    (he : (∏ a, (J a).val.map i) = (∏ b, (K b).val.map i').comap e.hom) :
    ∃! g : A.1 ≅ (alongBoundary i' K).1,
      g.hom ≫ (alongBoundary i' K).2.toTower.toBase = A.2.toTower.toBase ≫ e.hom := by
  obtain ⟨a, ha⟩ := exists_iso_alongBoundary_blowup_prod i J hd
  obtain ⟨b, hb⟩ := exists_iso_alongBoundary_blowup_prod i' K hk
  let g := a ≪≫ blowupIso e he ≪≫ b.symm
  have hg : g.hom ≫ (alongBoundary i' K).2.toTower.toBase = A.2.toTower.toBase ≫ e.hom := by
    rw [← hb]
    simp only [g, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      blowupIso_hom_blowupToBase, ← ha, Category.assoc]
  refine ⟨g, hg, ?_⟩
  intro u hu
  exact Iso.ext ((existsUnique_map_alongBoundary_of_prod_eq i J hd i' K hk e.hom he).unique hu hg)

/-- The comparison is cartesian whenever the blowup of the product commutes
with this base change. This holds in particular for flat maps of ambient schemes. -/
theorem isPullback_alongBoundary_of_prod_eq
    (e : X ⟶ X')
    [IsIso ((∏ b, (K b).val.map i').blowupBaseChangeHom e)]
    (he : (∏ a, (J a).val.map i) = (∏ b, (K b).val.map i').comap e)
    (g : A.1 ⟶ (alongBoundary i' K).1)
    (hg : g ≫ (alongBoundary i' K).2.toTower.toBase = A.2.toTower.toBase ≫ e) :
    IsPullback A.2.toTower.toBase g e (alongBoundary i' K).2.toTower.toBase := by
  let I := ∏ a, (J a).val.map i
  let L := ∏ b, (K b).val.map i'
  obtain ⟨a, ha⟩ := exists_iso_alongBoundary_blowup_prod i J hd
  obtain ⟨b, hb⟩ := exists_iso_alongBoundary_blowup_prod i' K hk
  have ha' : IsPullback A.2.toTower.toBase a.hom (𝟙 X) I.blowupToBase :=
    .of_vert_isIso ⟨by rw [Category.comp_id]; exact ha.symm⟩
  have hb' : IsPullback L.blowupToBase b.inv (𝟙 X') (alongBoundary i' K).2.toTower.toBase :=
    .of_vert_isIso ⟨by rw [Category.comp_id, ← hb, Iso.inv_hom_id_assoc]⟩
  have h := (ha'.paste_vert (L.isPullback_blowupMapOfEq_of_isIso he)).paste_vert hb'
  simp only [Category.id_comp, Category.comp_id] at h
  have heq := (existsUnique_map_alongBoundary_of_prod_eq i J hd i' K hk e he).unique hg h.w.symm
  exact heq.symm ▸ h

end TauCeti.AlgebraicGeometry.BlowupTower
