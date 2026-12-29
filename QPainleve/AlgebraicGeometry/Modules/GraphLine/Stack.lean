/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Fpqc
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core
public import TauCeti.CategoryTheory.Sites.Descent.Mapping.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Core
public import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Core

/-!
# The fpqc stack of lines on varying closed sections

The full subcategory of quasi-coherent modules cut out by `graphLines`
inherits fpqc descent. Passing to the core gives the moduli groupoid.
The comparison `graphLinesToGroupoids` identifies this core with the
intrinsic groupoid defined inside all modules, whose fibre over `T` is
the existing `graphLineProperty.FullSubcategory` for `T ×[S] X ⟶ T`.
-/

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped Pseudofunctor.StrongTrans

universe u

open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The property of a quasi-coherent sheaf on `T ×[S] X` of being a line
on a closed section over `T`. No presentation is part of the data. -/
def graphLines : (qcohPseudofunctor.mapping (Over.mk f)).ObjectProperty where
  prop i M := (Limits.pullback.fst i.as.unop.hom f).graphLineProperty (Core.mk M.obj)

@[simp] theorem graphLines_prop_iff (i : LocallyDiscrete (Over S)ᵒᵖ)
    (M : (qcohPseudofunctor.mapping (Over.mk f)).obj i) :
    (graphLines f).prop i M ↔
      (Limits.pullback.fst i.as.unop.hom f).graphLineProperty (Core.mk M.obj) := Iff.rfl

instance : (graphLines f).IsClosedUnderMapObj where
  map_obj {_ _ M} h a :=
    (isPullback_baseChangeMap f a.as.unop).graphLineProperty_pullback (M := Core.mk M.obj) h

instance : (graphLines f).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms i := by
    constructor
    intro M N e h
    let p := Limits.pullback.fst i.as.unop.hom f
    exact p.graphLineProperty.prop_of_iso (X := Core.mk M.obj) (Y := Core.mk N.obj)
      (Core.isoMk ((isQuasicoherent.prop _).ι.mapIso e)) h

instance : (graphLines f).IsLocal (Scheme.fpqcTopology.over S) where
  prop_of_covering {U M R} hR h := by
    obtain ⟨I, T, a, rfl⟩ := R.exists_eq_ofArrows
    have hg := (Scheme.fpqcTopology.ofArrows_mem_over_iff T a).mp hR
    have : M.obj.IsQuasicoherent := M.property
    apply (Hom.graphLineProperty_iff_of_mem_fpqcTopology _ (Core.mk M.obj)
      (fun i ↦ isPullback_baseChangeMap f (a i)) hg).mpr
    exact fun i ↦ h (a i) (Sieve.ofArrows_mk _ _ i)

/-- The groupoid of graph lines in the ambient module groupoid over each
test scheme. Its arrows are isomorphisms of the sheaves on the product. -/
def graphLineGroupoids :
    (modulesPseudofunctor.mapping (Over.mk f)).core.ObjectProperty where
  prop i := (Limits.pullback.fst i.as.unop.hom f).graphLineProperty

@[simp] theorem graphLineGroupoids_prop (i : LocallyDiscrete (Over S)ᵒᵖ) :
    (graphLineGroupoids f).prop i =
      (Limits.pullback.fst i.as.unop.hom f).graphLineProperty := by rfl

instance : (graphLineGroupoids f).IsClosedUnderMapObj where
  map_obj {_ _ M} h a :=
    (isPullback_baseChangeMap f a.as.unop).graphLineProperty_pullback (M := M) h

instance : (graphLineGroupoids f).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms i :=
    Hom.graphLineProperty_isClosedUnderIsomorphisms (Limits.pullback.fst i.as.unop.hom f)

/-- Forget the separate witness of quasi-coherence. -/
-- The component objects occur in the types of the map and naturality formulas.
@[expose] def graphLinesToGroupoids :
    (graphLines f).fullsubcategory.core ⟶ (graphLineGroupoids f).fullsubcategory :=
  let η : qcohPseudofunctor.mapping (Over.mk f) ⟶ modulesPseudofunctor.mapping (Over.mk f) :=
    ((Over.fiberProduct S).obj (Over.mk f)).op.toPseudofunctor.whiskerLeft
      (Pseudofunctor.ObjectProperty.ι isQuasicoherent)
  let ι : (graphLines f).fullsubcategory ⟶ qcohPseudofunctor.mapping (Over.mk f) :=
    Pseudofunctor.ObjectProperty.ι (graphLines f)
  (graphLineGroupoids f).lift (ι ≫ η).core (fun i M ↦ by
    rw [graphLineGroupoids_prop]
    exact (f.graphLines_prop_iff i M.of.obj).mp M.of.property)

@[simp] theorem graphLinesToGroupoids_app_obj_obj (i : LocallyDiscrete (Over S)ᵒᵖ)
    (M : (graphLines f).fullsubcategory.core.obj i) :
    (((graphLinesToGroupoids f).app i).toFunctor.obj M).obj = Core.mk M.of.obj.obj := rfl

@[simp] theorem graphLinesToGroupoids_app_map_hom_iso_hom (i : LocallyDiscrete (Over S)ᵒᵖ)
    {M N : (graphLines f).fullsubcategory.core.obj i} (φ : M ⟶ N) :
    (((graphLinesToGroupoids f).app i).toFunctor.map φ).hom.iso.hom = φ.iso.hom.hom.hom := rfl

@[simp] theorem graphLinesToGroupoids_naturality_hom_app_hom_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (M : (graphLines f).fullsubcategory.core.obj i) :
    (((graphLinesToGroupoids f).naturality a).hom.toNatTrans.app M).hom.iso.hom =
      𝟙 ((pullback (baseChangeMap f a.as.unop)).obj M.of.obj.obj) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  rfl

@[simp] theorem graphLinesToGroupoids_naturality_inv_app_hom_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j)
    (M : (graphLines f).fullsubcategory.core.obj i) :
    (((graphLinesToGroupoids f).naturality a).inv.toNatTrans.app M).hom.iso.hom =
      𝟙 ((pullback (baseChangeMap f a.as.unop)).obj M.of.obj.obj) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  rfl

instance graphLinesToGroupoids_isEquivalence (i : LocallyDiscrete (Over S)ᵒᵖ) :
    ((graphLinesToGroupoids f).app i).toFunctor.IsEquivalence := by
  let p := Limits.pullback.fst i.as.unop.hom f
  let Y := Limits.pullback i.as.unop.hom f
  let G : ObjectProperty Y.Modules := isQuasicoherent.prop (.mk (op Y))
  let F : ObjectProperty G.FullSubcategory := (graphLines f).prop i
  let L := p.graphLineProperty.lift (F.ι ⋙ G.ι).core (fun M ↦ M.of.property)
  change L.IsEquivalence
  have : L.EssSurj := by
    constructor
    intro M
    obtain ⟨h, -⟩ := (p.graphLineProperty_iff M.obj).mp M.property
    exact ⟨⟨⟨⟨M.obj.of, h⟩, M.property⟩⟩, ⟨Iso.refl _⟩⟩
  exact
    { essSurj := ‹L.EssSurj›
      faithful := ObjectProperty.instFaithfulFullSubcategoryLift _ _ _
      full := ObjectProperty.instFullFullSubcategoryLift _ _ _ }

/-- Graph lines, with no presentation or quasi-coherence witness included as data,
form an fpqc stack over the base of any scheme morphism. -/
instance graphLineGroupoids_isStack :
    (graphLineGroupoids f).fullsubcategory.IsStack (Scheme.fpqcTopology.over S) :=
  (Pseudofunctor.isStack_iff_of_isEquivalence (graphLinesToGroupoids f)
    (fun _ ↦ inferInstance)).mp inferInstance

end AlgebraicGeometry.Scheme.Hom
