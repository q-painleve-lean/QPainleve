/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map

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

/-- A bundled map to a transported monoid gives a scalar map to the
underlying transported object, with its induced monoid structure. -/
instance CategoryTheory.Mon.Hom.isMonHom_mapMon {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.LaxMonoidal]
    {A : Mon C} {B : Mon D} (a : B ⟶ F.mapMon.obj A) :
    IsMonHom (N := F.obj A.X) a.hom :=
  a.isMonHom_hom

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
@[reassoc] theorem baseChange_smul (M : Mod C A) :
    ModObj.smul (M := B) (X := ((baseChange F a).obj M).X) =
      a ▷ F.obj M.X ≫ μ F A M.X ≫ F.map (ModObj.smul (M := A) (X := M.X)) := by
  exact (scalarRestriction_smul a ((F.mapMod A).obj M).X).trans
    (congrArg (a ▷ F.obj M.X ≫ ·) (F.mapMod_obj_smul A M))

omit [MonObj A] [MonObj B] [IsMonHom a] [IsMonHom b] in
private theorem intertwine (t : F ⟶ G) [NatTrans.IsMonoidal t] (h : a ≫ t.app A = b)
    {X : C} (w : A ⊗ X ⟶ X) :
    (a ▷ F.obj X ≫ μ F A X ≫ F.map w) ≫ t.app X =
      B ◁ t.app X ≫ b ▷ G.obj X ≫ μ G A X ≫ G.map w := by
  rw [Category.assoc, Category.assoc, t.naturality, NatTrans.IsMonoidal.tensor_assoc,
    whiskerRight_comp_tensorHom_assoc, h, tensorHom_def', Category.assoc]

variable (e : F ≅ G) [NatTrans.IsMonoidal e.hom] (h : a ≫ e.hom.app A = b)

/-- A compatible monoidal isomorphism induces an isomorphism of base changes. -/
def baseChangeIso : baseChange F a ≅ baseChange G b :=
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
    erw [baseChange_smul, baseChange_smul]
    exact intertwine a b e.hom h (ModObj.smul (M := A) (X := M.X))))
    (fun f ↦ hom_ext _ _ (by
      erw [comp_hom, comp_hom, mkIso_hom_hom, mkIso_hom_hom]
      exact e.hom.naturality f.hom))

@[simp] theorem baseChangeIso_hom_app_hom (M : Mod C A) :
    ((baseChangeIso a b e h).hom.app M).hom = e.hom.app M.X := by
  simp only [baseChangeIso, NatIso.ofComponents_hom_app]
  erw [mkIso_hom_hom]
  rfl

@[simp] theorem baseChangeIso_inv_app_hom (M : Mod C A) :
    ((baseChangeIso a b e h).inv.app M).hom = e.inv.app M.X := by
  simp only [baseChangeIso, NatIso.ofComponents_inv_app]
  erw [mkIso_inv_hom]
  rfl

end

section

variable {F : C ⥤ C} [F.LaxMonoidal] (a : A ⟶ F.obj A) [IsMonHom a]
    (e : F ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom] (h : a ≫ e.hom.app A = 𝟙 A)

/-- A compatible comparison to the identity lifts to the identity on modules. -/
def baseChangeId : baseChange F a ≅ 𝟭 (Mod C A) :=
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
    erw [baseChange_smul]
    have H := intertwine a (𝟙 A) e.hom h (ModObj.smul (M := A) (X := M.X))
    simpa only [Functor.id_obj, Functor.id_map, id_μ, id_whiskerRight, Category.id_comp] using! H))
    (fun f ↦ hom_ext _ _ (by
      erw [comp_hom, comp_hom, mkIso_hom_hom, mkIso_hom_hom]
      exact e.hom.naturality f.hom))

@[simp] theorem baseChangeId_hom_app_hom (M : Mod C A) :
    ((baseChangeId a e h).hom.app M).hom = e.hom.app M.X := by
  simp only [baseChangeId, NatIso.ofComponents_hom_app]
  erw [mkIso_hom_hom]
  rfl

@[simp] theorem baseChangeId_inv_app_hom (M : Mod C A) :
    ((baseChangeId a e h).inv.app M).hom = e.inv.app M.X := by
  simp only [baseChangeId, NatIso.ofComponents_inv_app]
  erw [mkIso_inv_hom]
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
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
    erw [baseChange_smul c, baseChange_smul b ((baseChange F a).obj M), baseChange_smul a]
    have t := intertwine c (b ≫ G.map a) e.hom h (ModObj.smul (M := A) (X := M.X))
    change (c ▷ H.obj M.X ≫ μ H A M.X ≫ H.map (ModObj.smul (M := A) (X := M.X))) ≫
      e.hom.app M.X = R ◁ e.hom.app M.X ≫ b ▷ G.obj (F.obj M.X) ≫ μ G B (F.obj M.X) ≫
        G.map (a ▷ F.obj M.X ≫ μ F A M.X ≫ F.map (ModObj.smul (M := A) (X := M.X)))
    simpa only [comp_μ, Functor.comp_obj, Functor.comp_map, comp_whiskerRight,
      Category.assoc, μ_natural_left_assoc, Functor.map_comp] using t))
    (fun f ↦ hom_ext _ _ (by
      erw [comp_hom, comp_hom, mkIso_hom_hom, mkIso_hom_hom]
      exact e.hom.naturality f.hom))

@[simp] theorem baseChangeComp_hom_app_hom (M : Mod C A) :
    ((baseChangeComp a b c e h).hom.app M).hom = e.hom.app M.X := by
  simp only [baseChangeComp, NatIso.ofComponents_hom_app]
  erw [mkIso_hom_hom]
  rfl

@[simp] theorem baseChangeComp_inv_app_hom (M : Mod C A) :
    ((baseChangeComp a b c e h).inv.app M).hom = e.inv.app M.X := by
  simp only [baseChangeComp, NatIso.ofComponents_inv_app]
  erw [mkIso_inv_hom]
  rfl

end

end CategoryTheory.Mod
