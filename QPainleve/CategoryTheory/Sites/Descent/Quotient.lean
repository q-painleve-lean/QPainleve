/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent of local quotients

Quotients which remain epimorphic under restriction inherit descent data as
soon as the original transitions factor through them on pairwise overlaps.
Epimorphism cancellation gives the cocycle and compatibility with restriction.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {ι : Type*}
    {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (D : F.DescentData f)
    {Q : ∀ i, F.obj (.mk (op (X i)))} (π : ∀ i, D.obj i ⟶ Q i)

namespace DescentData

/-- A transition between two local quotients exists on any overlap if it exists
on a chosen fiber product. -/
theorem exists_quotient_transition {i j : ι} {P : C} {p : P ⟶ X i} {r : P ⟶ X j}
    (H : IsPullback p r (f i) (f j))
    (h : ∃ t, (F.map p.op.toLoc).toFunctor.map (π i) ≫ t =
      D.hom (p ≫ f i) p r rfl H.w.symm ≫ (F.map r.op.toLoc).toFunctor.map (π j))
    {Y : C} (q : Y ⟶ S) (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ∃ t, (F.map a.op.toLoc).toFunctor.map (π i) ≫ t =
      D.hom q a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map (π j) := by
  obtain ⟨t, ht⟩ := h
  let g := H.lift a b (ha.trans hb.symm)
  have hp : g ≫ p = a := H.lift_fst _ _ _
  have hr : g ≫ r = b := H.lift_snd _ _ _
  have hq : g ≫ p ≫ f i = q := by rw [reassoc_of% hp, ha]
  refine ⟨pullHom t g a b hp hr, ?_⟩
  have hc := congrArg (fun z ↦ pullHom z g a b hp hr) ht
  rw [pullHom_comp _ _ g a a b hp hp hr, pullHom_comp _ _ g a b b hp hr hr,
    pullHom_map, pullHom_map, D.pullHom_hom g _ q hq p r rfl H.w.symm a b hp hr] at hc
  exact hc

variable [he : ∀ i ⦃Y : C⦄ (a : Y ⟶ X i), Epi ((F.map a.op.toLoc).toFunctor.map (π i))]

variable (ht : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q),
    ∃ t, (F.map a.op.toLoc).toFunctor.map (π i) ≫ t =
      D.hom q a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map (π j))

/-- Descent data on a family of quotients, with compatibility of all lifts
forced by cancellation of the local quotient maps. -/
def quotient : F.DescentData f where
  obj := Q
  hom _ q _ _ a b ha hb := (ht q a b ha hb).choose
  hom_self _ q i a ha := by
    apply (cancel_epi ((F.map a.op.toLoc).toFunctor.map (π i))).mp
    rw [(ht q a a ha ha).choose_spec, D.hom_self q a ha, Category.comp_id, Category.id_comp]
  hom_comp _ q i j k a b c ha hb hc := by
    apply (cancel_epi ((F.map a.op.toLoc).toFunctor.map (π i))).mp
    rw [← Category.assoc, (ht q a b ha hb).choose_spec, Category.assoc,
      (ht q b c hb hc).choose_spec, ← Category.assoc, D.hom_comp q a b c ha hb hc,
      (ht q a c ha hc).choose_spec]
  pullHom_hom _ _ g q q' hq i j a b ha hb ga gb hga hgb := by
    apply (cancel_epi ((F.map ga.op.toLoc).toFunctor.map (π i))).mp
    have hc := congrArg (fun z ↦ pullHom z g ga gb hga hgb) (ht q a b ha hb).choose_spec
    rw [pullHom_comp _ _ g ga ga gb hga hga hgb, pullHom_comp _ _ g ga gb gb hga hgb hgb,
      pullHom_map, pullHom_map, D.pullHom_hom g _ q' hq a b ha hb ga gb hga hgb] at hc
    exact hc.trans (ht q' ga gb (by rw [← hga, Category.assoc, ha, hq])
      (by rw [← hgb, Category.assoc, hb, hq])).choose_spec.symm

/-- The projections assemble into a morphism to the quotient descent datum. -/
def toQuotient : D ⟶ D.quotient π ht where
  hom := π
  comm _ q _ _ a b ha hb := (ht q a b ha hb).choose_spec

/-- Identify a component of the quotient datum with the prescribed local quotient. -/
def quotientObjIso (i : ι) : (D.quotient π ht).obj i ≅ Q i := Iso.refl _

/-- The projections recover the given local maps under the component identifications. -/
@[reassoc (attr := simp)]
theorem toQuotient_hom (i : ι) :
    (D.toQuotient π ht).hom i ≫ (D.quotientObjIso π ht i).hom = π i :=
  Category.comp_id _

/-- A competing descent datum with the same local projections is uniquely
isomorphic to the quotient by an isomorphism inducing the prescribed identifications. -/
theorem existsUnique_quotientIso (N : F.DescentData f) (p : D ⟶ N)
    (e : ∀ i, Q i ≅ N.obj i) (hp : ∀ i, π i ≫ (e i).hom = p.hom i) :
    ∃! k : D.quotient π ht ≅ N, ∀ i, isoApp k i = D.quotientObjIso π ht i ≪≫ e i := by
  let u := fun i ↦ D.quotientObjIso π ht i ≪≫ e i
  have hu (i : ι) : (D.toQuotient π ht).hom i ≫ (u i).hom = p.hom i := by
    exact (D.toQuotient_hom_assoc π ht i _).trans (hp i)
  have epi (i : ι) {Y : C} (a : Y ⟶ X i) :
      Epi ((F.map a.op.toLoc).toFunctor.map ((D.toQuotient π ht).hom i)) := he i a
  refine ⟨isoMk u ?_, ?_, ?_⟩
  · intro Y q i j a b ha hb
    rw [← cancel_epi ((F.map a.op.toLoc).toFunctor.map ((D.toQuotient π ht).hom i)),
      ← Functor.map_comp_assoc, hu, p.comm q a b ha hb,
      (D.toQuotient π ht).comm_assoc q a b ha hb, ← Functor.map_comp, hu]
  · exact fun i ↦ isoApp_isoMk _ _ i
  · intro k hk
    apply Iso.ext
    apply hom_ext
    intro i
    rw [← isoApp_hom, ← isoApp_hom, hk, isoApp_isoMk]

end DescentData

variable {M : F.obj (.mk (op S))}

/-- For an effective descent family, universally epimorphic local maps glue whenever
they admit compatible transitions over a choice of pairwise fiber products. -/
theorem exists_glue_quotients [(F.toDescentData f).IsEquivalence]
    (p : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ⟶ Q i)
    (he : ∀ i ⦃Y : C⦄ (a : Y ⟶ X i), Epi ((F.map a.op.toLoc).toFunctor.map (p i)))
    {P : ι → ι → C} {a : ∀ i j, P i j ⟶ X i} {b : ∀ i j, P i j ⟶ X j}
    (H : ∀ i j, IsPullback (a i j) (b i j) (f i) (f j))
    (h : ∀ i j, ∃ t, (F.map (a i j).op.toLoc).toFunctor.map (p i) ≫ t =
      ((F.toDescentData f).obj M).hom (a i j ≫ f i) (a i j) (b i j) rfl (H i j).w.symm ≫
        (F.map (b i j).op.toLoc).toFunctor.map (p j)) :
    ∃ (N : F.obj (.mk (op S))) (g : M ⟶ N), ∀ i,
      ∃ e : (F.map (f i).op.toLoc).toFunctor.obj N ≅ Q i,
        (F.map (f i).op.toLoc).toFunctor.map g ≫ e.hom = p i := by
  let D := (F.toDescentData f).obj M
  let ht := fun ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ ↦
    D.exists_quotient_transition p (H i j) (h i j) q
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F.toDescentData f) (D.quotient p (he := he) ht)
  obtain ⟨g, hg⟩ := (F.toDescentData f).map_surjective (D.toQuotient p (he := he) ht ≫ e.inv)
  refine ⟨N, g, fun i ↦ ⟨DescentData.isoApp e i ≪≫ D.quotientObjIso p (he := he) ht i, ?_⟩⟩
  have hc : (F.toDescentData f).map g ≫ e.hom = D.toQuotient p (he := he) ht := by
    rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hi := congrArg (fun z ↦ z.hom i) hc
  rw [DescentData.comp_hom, ← DescentData.isoApp_hom] at hi
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (D.quotientObjIso p (he := he) ht i).hom) hi).trans
      (D.toQuotient_hom p (he := he) ht i)

end CategoryTheory.Pseudofunctor
