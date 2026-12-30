/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.LiftIso
public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Functoriality
import TauCeti.CategoryTheory.Monoidal.Mod.OfMap

/-!
# Comparing base changes of internal modules

Given a lax monoidal functor `F` and a monoid map `B ⟶ F.obj A`, apply
`F.mapMod A` and then restrict scalars. A monoidal comparison of the
underlying functors lifts whenever it intertwines the maps on the scalars.
The scalar maps themselves need not be invertible.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace CategoryTheory.Mod

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {A : C} [MonObj A] {B : D} [MonObj B] {R : E} [MonObj R]

/-- Apply a monoidal functor to a module and restrict the resulting action
along the specified monoid morphism. -/
abbrev baseChange (F : C ⥤ D) [F.LaxMonoidal] (a : B ⟶ F.obj A) [IsMonHom a] :
    Mod C A ⥤ Mod D B :=
  F.mapMod A ⋙ comap a

section

variable {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (a : B ⟶ F.obj A) [IsMonHom a]
    (b : B ⟶ G.obj A) [IsMonHom b]

/-- The action after base change consists of the scalar map, the tensor
comparison and the image of the original action. -/
@[reassoc (attr := simp↓)] theorem baseChange_smul (M : Mod C A) :
    ModObj.smul (M := B) (X := ((baseChange F a).obj M).X) =
      a ▷ F.obj M.X ≫ μ F A M.X ≫ F.map (ModObj.smul (M := A) (X := M.X)) := by
  exact (scalarRestriction_smul a ((F.mapMod A).obj M).X).trans
    (congrArg (a ▷ F.obj M.X ≫ ·) (F.mapMod_obj_smul A M))

open scoped CategoryTheory.MonObj in
/-- A common restriction of scalars detects the intertwining identity for
the comparison of the two acting objects. The comparison need not be invertible. -/
theorem baseChange_intertwine (F : C ⥤ E) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (a : R ⟶ F.obj A) (b : R ⟶ G.obj B) [IsMonHom a] [IsMonHom b] {M : Mod C A} {N : Mod D B}
    [Epi (a ▷ F.obj M.X)] (c : F.obj A ⟶ G.obj B) (hc : a ≫ c = b)
    (t : (baseChange F a).obj M ⟶ (baseChange G b).obj N) :
    Functor.LaxMonoidal.μ F A M.X ≫ F.map γ[A, M.X] ≫ t.hom =
      (c ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ G B N.X ≫ G.map γ[B, N.X] := by
  apply (cancel_epi (a ▷ F.obj M.X)).mp
  have h := t.isModHom.smul_hom
  erw [baseChange_smul, baseChange_smul, Category.assoc, Category.assoc] at h
  erw [whiskerRight_comp_tensorHom_assoc, hc, tensorHom_def', Category.assoc]
  exact h

omit [MonObj B] [IsMonHom a] [IsMonHom b] in
/-- A monoidal transformation intertwines the transported actions after restriction
of scalars whenever its component on the acting object identifies the scalar maps. -/
theorem _root_.CategoryTheory.NatTrans.baseChange_intertwine
    (t : F ⟶ G) [NatTrans.IsMonoidal t] (h : a ≫ t.app A = b)
    (M : Mod C A) :
    (a ▷ F.obj M.X ≫ μ F A M.X ≫ F.map (ModObj.smul (M := A) (X := M.X))) ≫ t.app M.X =
      B ◁ t.app M.X ≫ b ▷ G.obj M.X ≫ μ G A M.X ≫ G.map (ModObj.smul (M := A) (X := M.X)) := by
  have ht := t.tensorHom_app_comp_smul (hFX := F.modObjObj A M.X) (hGX := G.modObjObj A M.X)
    (F.mapMod_obj_smul A M) (G.mapMod_obj_smul A M)
  erw [Functor.mapMod_obj_smul, Functor.mapMod_obj_smul] at ht
  rw [Category.assoc, ← ht, whiskerRight_comp_tensorHom_assoc, h, tensorHom_def', Category.assoc]

variable (e : F ≅ G) [NatTrans.IsMonoidal e.hom] (h : a ≫ e.hom.app A = b)

/-- A compatible monoidal isomorphism induces an isomorphism of base changes. -/
def baseChangeIso : baseChange F a ≅ baseChange G b :=
  liftIso (Functor.isoWhiskerLeft (Mod.forget A) e) (fun M ↦ by
    erw [baseChange_smul, baseChange_smul]
    exact NatTrans.baseChange_intertwine a b e.hom h M)

@[simp] theorem baseChangeIso_hom_app_hom (M : Mod C A) :
    ((baseChangeIso a b e h).hom.app M).hom = e.hom.app M.X := by
  erw [baseChangeIso, liftIso_hom_app_hom]
  rfl

@[simp] theorem baseChangeIso_inv_app_hom (M : Mod C A) :
    ((baseChangeIso a b e h).inv.app M).hom = e.inv.app M.X := by
  erw [baseChangeIso, liftIso_inv_app_hom]
  rfl

end

section

variable {F : C ⥤ C} [F.LaxMonoidal] (a : A ⟶ F.obj A) [IsMonHom a]
    (e : F ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom] (h : a ≫ e.hom.app A = 𝟙 A)

/-- A compatible comparison to the identity lifts to the identity on modules. -/
def baseChangeId : baseChange F a ≅ 𝟭 (Mod C A) :=
  liftIso (Functor.isoWhiskerLeft (Mod.forget A) e) (fun M ↦ by
    erw [baseChange_smul]
    have H := NatTrans.baseChange_intertwine a (𝟙 A) e.hom h M
    simpa only [Functor.id_obj, Functor.id_map, id_μ, id_whiskerRight, Category.id_comp] using! H)

@[simp] theorem baseChangeId_hom_app_hom (M : Mod C A) :
    ((baseChangeId a e h).hom.app M).hom = e.hom.app M.X := by
  erw [baseChangeId, liftIso_hom_app_hom]
  rfl

@[simp] theorem baseChangeId_inv_app_hom (M : Mod C A) :
    ((baseChangeId a e h).inv.app M).hom = e.inv.app M.X := by
  erw [baseChangeId, liftIso_inv_app_hom]
  rfl

end

section

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (a : B ⟶ F.obj A) [IsMonHom a] (b : R ⟶ G.obj B) [IsMonHom b]
    (c : R ⟶ H.obj A) [IsMonHom c]
    (e : H ≅ F ⋙ G) [NatTrans.IsMonoidal e.hom] (h : c ≫ e.hom.app A = b ≫ G.map a)

/-- A comparison to a composite lifts to the two successive base changes. -/
def baseChangeComp : baseChange H c ≅ baseChange F a ⋙ baseChange G b :=
  liftIso (Functor.isoWhiskerLeft (Mod.forget A) e) (fun M ↦ by
    erw [baseChange_smul c, baseChange_smul b ((baseChange F a).obj M), baseChange_smul a]
    have t := NatTrans.baseChange_intertwine c (b ≫ G.map a) e.hom h M
    change (c ▷ H.obj M.X ≫ μ H A M.X ≫ H.map (ModObj.smul (M := A) (X := M.X))) ≫
      e.hom.app M.X = R ◁ e.hom.app M.X ≫ b ▷ G.obj (F.obj M.X) ≫ μ G B (F.obj M.X) ≫
        G.map (a ▷ F.obj M.X ≫ μ F A M.X ≫ F.map (ModObj.smul (M := A) (X := M.X)))
    simpa only [comp_μ, Functor.comp_obj, Functor.comp_map, comp_whiskerRight,
      Category.assoc, μ_natural_left_assoc, Functor.map_comp] using t)

@[simp] theorem baseChangeComp_hom_app_hom (M : Mod C A) :
    ((baseChangeComp a b c e h).hom.app M).hom = e.hom.app M.X := by
  erw [baseChangeComp, liftIso_hom_app_hom]
  rfl

@[simp] theorem baseChangeComp_inv_app_hom (M : Mod C A) :
    ((baseChangeComp a b c e h).inv.app M).hom = e.inv.app M.X := by
  erw [baseChangeComp, liftIso_inv_app_hom]
  rfl

end

end CategoryTheory.Mod
