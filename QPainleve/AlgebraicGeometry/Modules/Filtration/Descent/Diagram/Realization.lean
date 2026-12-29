/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Actions
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Restriction

/-! # Realization of labelled descent data on a flat cover -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Scheme.{max u v w}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {G : Type w} (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)

variable (D : P.fullsubcategory.DescentData f)
    (hq : ∀ i, (D.obj i).obj.W.X.IsQuasicoherent)

open CategoryTheory.Mod (Labelled)

/-- Realize a compatible family before imposing the global condition. -/
theorem exists_ambient_lifts
    (ha : ∀ i, IsIso (algebraAtMap A (f i)).hom)
    (he : ∀ i j, Epi (algebraAtMap A (coverOverlap f i j).val.1).hom)
    [hflat : ∀ i, Flat (f i).left]
    (hf : Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ Scheme.fpqcTopology Y.left)
    (hs : ∀ i l k, (Subobject.underlying.obj ((D.obj i).obj.step l k)).IsQuasicoherent) :
    ∃ (M : QuasicoherentSheaf Y.left)
      (e : (qcohPseudofunctor.toDescentData (fun i ↦ (f i).left)).obj M ≅
        underlyingDatum.{u, v, w} f P D hq)
      (X : Labelled.OnObject I G (algebraAt A Y).X (M.obj : Y.left.Modules))
      (t : ∀ i, (D.obj i).obj ⟶ (A.labelledMap I G (f i).op.toLoc).obj X.labelled),
        ∀ i, (t i).iso.hom.hom =
          eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm ≫
            (qcohPullbackIsoOfToDescentDataIso e i).inv := by
  let Δ := underlyingDatum.{u, v, w} f P D hq
  let F := qcohPseudofunctor.toDescentData (fun i ↦ (f i).left)
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor _ hf
  let M := F.objPreimage Δ
  let e : F.obj M ≅ Δ := F.objObjPreimageIso Δ
  let a (i : J) : (algebraAt A (T i)).X ⟶ (pullback (f i).left).obj (algebraAt A Y).X :=
    (algebraAtMap A (f i)).hom
  let Z := localStructures.{u, v, w} f P D hq
  have hZ (i : J) (l : I) (k : G) : (Subobject.underlying.obj ((Z i).2 l k)).IsQuasicoherent := by
    unfold Z
    rw [localStructures_step]
    exact (SheafOfModules.isQuasicoherent (T i).left.ringCatSheaf).prop_of_iso
      (Subobject.mapIsoToOrderIsoObjIso _ _) (hs i l k)
  have H := @hasDescentStructure_iff_existsUnique Y.left J (fun i ↦ (T i).left)
    (fun i ↦ (f i).left) I G (algebraAt A Y).X (algebraAt A Y).mon
    (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
    a (fun i ↦ algebraAtMap_isMonHom A (f i)) Δ M e Z ha hf hflat hZ
  obtain ⟨X, ⟨_, hX⟩, _⟩ := H.mp (localStructures_descent.{u, v, w} f P D hq ha he)
  have Ht := @eq_restrictDescentStructure_iff_mapLabelled Y.left J (fun i ↦ (T i).left)
    (fun i ↦ (f i).left) I G (algebraAt A Y).X (algebraAt A Y).mon
    (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
    a (fun i ↦ algebraAtMap_isMonHom A (f i)) Δ M e X Z
  choose t ht using fun i ↦ (Ht.mp hX i).exists
  refine ⟨M, e, X, fun i ↦ eqToHom (localStructures_labelled.{u, v, w} f P D hq i).symm ≫ t i,
    fun i ↦ ?_⟩
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (algebraAt A (T i)).X
  change V.map (eqToHom _ ≫ t i) = _
  erw [V.map_comp, eqToHom_map]
  exact congrArg (eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm ≫ ·) (ht i)

variable [P.IsClosedUnderIsomorphisms]

/-- Realize the labels and scalar actions on a quasi-coherent realization
of the sheaf datum. The detection hypothesis is needed only for modules
with quasi-coherent underlying sheaves. -/
theorem exists_labelled_lifts
    (ha : ∀ i, IsIso (algebraAtMap A (f i)).hom)
    (he : ∀ i j, Epi (algebraAtMap A (coverOverlap f i j).val.1).hom)
    [hflat : ∀ i, Flat (f i).left]
    (hf : Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ Scheme.fpqcTopology Y.left)
    (hs : ∀ i l k, (Subobject.underlying.obj ((D.obj i).obj.step l k)).IsQuasicoherent)
    (detect : ∀ M : Labelled I G (algebraAt A Y).X, M.W.X.IsQuasicoherent →
      (∀ i, P.prop (O (T i)) ((A.labelledMap I G (f i).op.toLoc).obj M)) → P.prop (O Y) M) :
    ∃ (M : P.Obj (O Y)) (hM : M.obj.W.X.IsQuasicoherent)
      (e : (qcohPseudofunctor.toDescentData (fun i ↦ (f i).left)).obj ⟨M.obj.W.X, hM⟩ ≅
        underlyingDatum.{u, v, w} f P D hq)
      (t : ∀ i, D.obj i ⟶ ((P.fullsubcategory.toDescentData f).obj M).obj i),
        ∀ i, (t i).hom.iso.hom.hom =
          eqToHom (underlyingDatum_obj.{u, v, w} f P D hq i).symm ≫
            (qcohPullbackIsoOfToDescentDataIso e i).inv := by
  obtain ⟨M, e, X, t, ht⟩ := exists_ambient_lifts.{u, v, w} f P D hq ha he hf hs
  have hP : P.prop (O Y) X.labelled := by
    refine detect X.labelled M.property fun i ↦ ?_
    let g := (@Groupoid.isoEquivHom (Labelled I G (algebraAt A (T i)).X) _ _ _).symm (t i)
    exact (P.prop (O (T i))).prop_of_iso g (D.obj i).property
  exact ⟨⟨X.labelled, hP⟩, M.property, e, fun i ↦ ObjectProperty.homMk (t i), ht⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
