/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Diagram.Actions
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Property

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

/-- Obtain effective lifts in the full subcategories,
identifying their sources with the components of a slice descent datum. -/
private theorem effective_lifts {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    {f : ∀ i, T i ⟶ Y} {I G : Type*} {A : Y.Modules} [MonObj A]
    {B : ∀ i, (T i).Modules} [∀ i, MonObj (B i)]
    (a : ∀ i, B i ⟶ (pullback (f i)).obj A) [∀ i, IsMonHom (a i)]
    {Δ : qcohPseudofunctor.DescentData f} [∀ i, IsIso (a i)] [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (P : ObjectProperty (Labelled I G A)) (Q : ∀ i, ObjectProperty (Labelled I G (B i)))
    [∀ i, (Q i).IsClosedUnderIsomorphisms]
    (pres : ∀ i (M : P.FullSubcategory), Q i
      (((pullback (f i)).mapLabelled ⋙ Labelled.restrict (a i)).obj M.obj))
    (Z : LocalStructures I G B Δ)
    (W : ∀ i, (Q i).FullSubcategory) (hW : ∀ i, (Z i).labelled = (W i).obj)
    (hs : ∀ i l k, ((W i).obj.step l k : (T i).Modules).IsQuasicoherent)
    (h : HasDescentStructure a Z)
    (detect : ∀ M : Labelled I G A, M.W.X.IsQuasicoherent →
      (∀ i, Q i (((pullback (f i)).mapLabelled ⋙ Labelled.restrict (a i)).obj M)) → P M) :
    ∃ (M : P.FullSubcategory) (hM : M.obj.W.X.IsQuasicoherent)
      (e : (qcohPseudofunctor.toDescentData f).obj ⟨M.obj.W.X, hM⟩ ≅ Δ)
      (t : ∀ i, W i ⟶ ((Q i).lift (P.ι ⋙
        ((pullback (f i)).mapLabelled ⋙ Labelled.restrict (a i))) (pres i)).obj M),
        ∀ i, (t i).hom.iso.hom.hom = eqToHom (congrArg (fun N ↦ N.W.X) (hW i)).symm ≫
          (qcohPullbackIsoOfToDescentDataIso e i).inv := by
  have hs' (i : J) : ∀ l k, ((Z i).2 l k : (T i).Modules).IsQuasicoherent := by
    change ∀ l k, ((Z i).labelled.step l k : (T i).Modules).IsQuasicoherent
    rw [hW i]
    exact hs i
  obtain ⟨M, e, X, ⟨hP, t⟩, _⟩ :=
    HasDescentStructure.effective_of_property a hf P Q pres Z
      (fun i ↦ (hW i).symm ▸ (W i).property) hs' h
      (fun M e X hX ↦ detect X.labelled M.property
        ((forall_mapLabelled_iff_restrictDescentStructure a e X Q).mpr hX))
  choose t ht using fun i ↦ (t i).exists
  refine ⟨⟨X.labelled, hP⟩, M.property, e,
    fun i ↦ ObjectProperty.homMk (eqToHom (hW i).symm ≫ (t i).hom), fun i ↦ ?_⟩
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (B i)
  change V.map (eqToHom _ ≫ (t i).hom) = _
  erw [V.map_comp, eqToHom_map]
  exact congrArg (eqToHom (congrArg (fun N ↦ N.W.X) (hW i)).symm ≫ ·) (ht i)

variable [∀ i, (P.prop (LocallyDiscrete.mk (op (T i)))).IsClosedUnderIsomorphisms]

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
  let Z := localStructures.{u, v, w} f P D hq
  let Q (i : J) : ObjectProperty (Labelled I G (algebraAt A (T i)).X) := P.prop (O (T i))
  let a (i : J) : (algebraAt A (T i)).X ⟶ (pullback (f i).left).obj (algebraAt A Y).X :=
    (algebraAtMap A (f i)).hom
  have pres (i : J) (M : P.Obj (O Y)) :=
    P.map_obj M.property (f i).op.toLoc
  let Δ := underlyingDatum.{u, v, w} f P D hq
  exact @effective_lifts Y.left J (fun i ↦ (T i).left)
    (fun i ↦ (f i).left) I G (algebraAt A Y).X (algebraAt A Y).mon
    (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
    a (fun i ↦ algebraAtMap_isMonHom A (f i)) Δ ha hflat hf (P.prop (O Y)) Q
    (fun i ↦ inferInstanceAs (P.prop (O (T i))).IsClosedUnderIsomorphisms)
    pres Z D.obj (localStructures_labelled.{u, v, w} f P D hq)
    hs (localStructures_descent.{u, v, w} f P D hq ha he) detect

end AlgebraicGeometry.Scheme.Modules.Filtration
