/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Sheaf
public import QPainleve.ToricQConnection.Filtration.Sheaf.Restriction

/-!
# Transport along an isomorphism of torsors
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Multiplicative Module QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.FilteredFibre
universe u

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    {P Q : Sheaf.Torsor G} (e : P ≅ Q)

local notation "Lines" => χ.transport hJ hZ
local notation "Fam" => family o hN χ hJ hZ q
local notation "Φ" => Functor.mapIso Fam e

variable {I : Type*} [Fintype I] {v : I → N} (d : I → ℤ) (k : ℤ)
    {p : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules}
    {r : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) Q ≅ 𝟙_ Y.Modules}
    (h : ∀ i, ((χ.transport hJ hZ).map e.hom).app ⟨ofAdd (o.intersectionForm (v i))⟩ ≫
      (r i).hom = (p i).hom)

local notation "FP" => FilteredFibre o hN χ hJ hZ q P v p d k
local notation "FQ" => FilteredFibre o hN χ hJ hZ q Q v r d k

/-- An evaluation-preserving isomorphism induces an equivalence of the filtered
fibres, contravariantly in the torsor.
The step and arrow formulas use definitional equality of the two carrier sheaves. -/
@[expose] def transport : FQ ≌ FP := by
  let a : ((Fam).obj P).X ≅ ((Fam).obj Q).X := (Mon.forget _).mapIso (Φ)
  haveI : IsMonHom a.hom := (Φ).hom.isMonHom_hom
  exact Filtration.Filtered.restrictEquivalence (A := ((Fam).obj Q).X) (B := ((Fam).obj P).X)
    (K := fun m : Dual ℤ N ↦ ((Lines).obj P).obj ⟨ofAdd m⟩)
    (L := fun m : Dual ℤ N ↦ ((Lines).obj Q).obj ⟨ofAdd m⟩) a
    (fun m ↦ (((Lines).mapIso e).app ⟨ofAdd m⟩).hom)
    (ι_family_map o hN χ hJ hZ q e.hom)
    (fun i ↦ normalized_family_map o hN χ hJ hZ q e.hom _ (p i) (r i) (h i))

local notation "R" => transport o hN χ hJ hZ q e d k h

/-- Transport restricts the module action along the induced map of algebras. -/
@[simp] theorem transport_module (X : FQ) :
    ((R).functor.obj X).obj.W = (Mod.comap (Φ).hom.hom).obj X.obj.W := by
  dsimp only [transport]
  erw [Filtration.Filtered.restrictEquivalence_module]
  rfl

/-- Transport fixes each step of the filtration. -/
@[simp] theorem transport_step (X : FQ) (i : I) (n : ℤ) :
    ((R).functor.obj X).obj.step i n = X.obj.step i n := by
  dsimp only [transport]
  erw [Filtration.Filtered.restrictEquivalence_step]

/-- The underlying sheaf map of an isomorphism does not change. -/
@[simp] theorem transport_map_hom {X Z : FQ} (f : X ⟶ Z) :
    ((R).functor.map f).hom.iso.hom.hom = f.hom.iso.hom.hom := by
  dsimp only [transport]
  erw [Filtration.Filtered.restrictEquivalence_map_iso]
  rfl

/-- Keeping every step also keeps its intersection at every multi-index. -/
@[simp] theorem transport_window (X : FQ) (t : I → ℤ) :
    Filtration.Filtered.window ((R).functor.obj X) t = Filtration.Filtered.window X t := by
  simp only [Filtration.Filtered.window_eq_iInf, transport_step]
  rfl

/-- The inverse transport uses the inverse map of algebras. -/
@[simp] theorem transport_inverse_module (X : FP) :
    ((R).inverse.obj X).obj.W = (Mod.comap (Φ).inv.hom).obj X.obj.W := by
  dsimp only [transport]
  erw [Filtration.Filtered.restrictEquivalence_inverse_module]
  rfl

/-- The inverse equivalence likewise keeps every step. -/
@[simp] theorem transport_inverse_step (X : FP) (i : I) (n : ℤ) :
    ((R).inverse.obj X).obj.step i n = X.obj.step i n := by
  dsimp only [transport]
  erw [Filtration.Filtered.restrictEquivalence_inverse_step]

/-- On the way back the underlying maps are also unchanged. -/
@[simp] theorem transport_inverse_map_hom {X Z : FP} (f : X ⟶ Z) :
    ((R).inverse.map f).hom.iso.hom.hom = f.hom.iso.hom.hom := by
  dsimp only [transport]
  erw [Filtration.Filtered.restrictEquivalence_inverse_map_iso]
  rfl

/-- Keeping every step also keeps its intersection at every multi-index. -/
@[simp] theorem transport_inverse_window (X : FP) (t : I → ℤ) :
    Filtration.Filtered.window ((R).inverse.obj X) t = Filtration.Filtered.window X t := by
  simp only [Filtration.Filtered.window_eq_iInf, transport_inverse_step]
  rfl

@[simp] theorem transport_unitIso_hom_app_hom (X : FQ) :
    ((R).unitIso.hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  by
    dsimp only [transport]
    erw [Filtration.Filtered.restrictEquivalence_unitIso_hom_app_hom]

@[simp] theorem transport_unitIso_inv_app_hom (X : FQ) :
    ((R).unitIso.inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  by
    dsimp only [transport]
    erw [Filtration.Filtered.restrictEquivalence_unitIso_inv_app_hom]

@[simp] theorem transport_counitIso_hom_app_hom (X : FP) :
    ((R).counitIso.hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  by
    dsimp only [transport]
    erw [Filtration.Filtered.restrictEquivalence_counitIso_hom_app_hom]

@[simp] theorem transport_counitIso_inv_app_hom (X : FP) :
    ((R).counitIso.inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  by
    dsimp only [transport]
    erw [Filtration.Filtered.restrictEquivalence_counitIso_inv_app_hom]

variable {S : Sheaf.Torsor G} (e' : Q ≅ S)
    {s : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) S ≅ 𝟙_ Y.Modules}
    (h' : ∀ i, ((χ.transport hJ hZ).map e'.hom).app ⟨ofAdd (o.intersectionForm (v i))⟩ ≫
      (s i).hom = (r i).hom)

local notation "FS" => FilteredFibre o hN χ hJ hZ q S v s d k

section

variable {C : Type*} [Category* C]
    {F H : C ⥤ FilteredFibre o hN χ hJ hZ q P v p d k}
    (E : {α : ∀ X, (F.obj X).obj.W ≅ (H.obj X).obj.W //
      ∀ {X Z} (f : X ⟶ Z), (F.map f).hom.iso.hom ≫ (α Z).hom =
        (α X).hom ≫ (H.map f).hom.iso.hom})
    (hx : ∀ X, (F.obj X).obj.W.X = (H.obj X).obj.W.X)
    (hi : ∀ X, (E.val X).hom.hom = eqToHom (hx X))
    (hs : ∀ X (i : I) (n : ℤ), Subobject.mapIsoToOrderIso (eqToIso (hx X))
      ((F.obj X).obj.step i n) = (H.obj X).obj.step i n)

include E hx hi hs in
private def liftComparison : F ≅ H := by
  refine NatIso.ofComponents (fun X ↦ ?_) ?_
  · refine ObjectProperty.isoMk _ ((Groupoid.isoEquivHom (F.obj X).obj (H.obj X).obj).symm
      ⟨E.val X, fun i n ↦ ?_⟩)
    have he : (Mod.forget _).mapIso (E.val X) = eqToIso (hx X) := Iso.ext (hi X)
    exact (congrArg (fun z ↦ Subobject.mapIsoToOrderIso z ((F.obj X).obj.step i n))
      he).trans (hs X i n)
  · intro X Z f
    apply ObjectProperty.hom_ext
    apply CategoryTheory.Mod.Labelled.hom_ext
    exact Iso.ext (E.property f)

private theorem liftComparison_hom_app_hom (X : C) :
    ((liftComparison o hN χ hJ hZ q d k (p := p) E hx hi hs).hom.app X).hom.iso.hom.hom =
      eqToHom (hx X) := hi X

end

/-- Transport along an identity torsor isomorphism is naturally the identity. -/
def transportReflIso :
    (transport o hN χ hJ hZ q (Iso.refl P) d k (p := p) (r := p)
      (by intro i; simp)).functor ≅ 𝟭 FP := by
  let a := ((Fam).map (𝟙 P)).hom
  have : IsMonHom a := ((Fam).map (𝟙 P)).isMonHom_hom
  have ha : a = 𝟙 ((Fam).obj P).X := by unfold a; rw [CategoryTheory.Functor.map_id]; rfl
  let E := Mod.comapCongr (D := Y.Modules) ha ≪≫ Mod.comapId _
  refine liftComparison o hN χ hJ hZ q d k (p := p)
    ⟨fun X ↦ E.app X.obj.W, fun f ↦ E.hom.naturality f.hom.iso.hom⟩
    (fun X ↦ rfl) (fun X ↦ ?_) (fun X i n ↦ Subobject.map_id _)
  change (E.hom.app X.obj.W).hom = 𝟙 X.obj.W.X
  dsimp only [E, Iso.trans_hom]
  erw [NatTrans.comp_app, Mod.comp_hom, Mod.comapCongr_hom_app_hom,
    Mod.comapId_hom_app_hom, Category.id_comp]

@[simp] theorem transportReflIso_hom_app_hom (X : FP) :
    ((transportReflIso o hN χ hJ hZ q d k (p := p)).hom.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  dsimp only [transportReflIso]
  erw [liftComparison_hom_app_hom]
  rfl

@[simp] theorem transportReflIso_inv_app_hom (X : FP) :
    ((transportReflIso o hN χ hJ hZ q d k (p := p)).inv.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  have H := (transportReflIso o hN χ hJ hZ q d k (p := p)).hom_inv_id_app X
  apply_fun Filtration.Filtered.underlying.map at H
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    Filtration.Filtered.underlying_map, Filtration.Filtered.underlying_map,
    transportReflIso_hom_app_hom, Category.id_comp] at H
  exact H

local notation "R'" => transport o hN χ hJ hZ q e' d k h'

/-- Pulling back along a composite agrees with the two successive transports. -/
def transportTransIso :
    (transport o hN χ hJ hZ q (e ≪≫ e') d k (p := p) (r := s) (by
      intro i
      erw [Iso.trans_hom, CategoryTheory.Functor.map_comp, NatTrans.comp_app,
        Category.assoc, h', h])).functor ≅
      (R').functor ⋙ (R).functor := by
  have ha : ((Fam).map (e.hom ≫ e'.hom)).hom = (Φ).hom.hom ≫ ((Fam).map e'.hom).hom := by
    rw [CategoryTheory.Functor.map_comp]
    rfl
  let E := Mod.comapCongr (D := Y.Modules) ha ≪≫ Mod.comapComp _ _
  refine liftComparison o hN χ hJ hZ q d k (p := p)
    ⟨fun X ↦ E.app X.obj.W, fun f ↦ E.hom.naturality f.hom.iso.hom⟩
    (fun X ↦ rfl) (fun X ↦ ?_) (fun X i n ↦ Subobject.map_id _)
  change (E.hom.app X.obj.W).hom = 𝟙 X.obj.W.X
  dsimp only [E, Iso.trans_hom]
  erw [NatTrans.comp_app, Mod.comp_hom, Mod.comapCongr_hom_app_hom,
    Mod.comapComp_hom_app_hom, Category.id_comp]

@[simp] theorem transportTransIso_hom_app_hom (X : FS) :
    ((transportTransIso o hN χ hJ hZ q e d k h e' h').hom.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  dsimp only [transportTransIso]
  erw [liftComparison_hom_app_hom]
  rfl

@[simp] theorem transportTransIso_inv_app_hom (X : FS) :
    ((transportTransIso o hN χ hJ hZ q e d k h e' h').inv.app X).hom.iso.hom.hom =
      𝟙 X.obj.W.X := by
  have H := (transportTransIso o hN χ hJ hZ q e d k h e' h').hom_inv_id_app X
  apply_fun Filtration.Filtered.underlying.map at H
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
    Filtration.Filtered.underlying_map, Filtration.Filtered.underlying_map,
    transportTransIso_hom_app_hom, Category.id_comp] at H
  exact H

end QPainleve.ToricQConnection.FilteredFibre
