/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Constraints
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Window.Comparison
import QPainleve.CategoryTheory.EqToHom

/-! # The pseudonatural family of nonzero windows -/

public noncomputable section

open CategoryTheory.Mod.Labelled.Restricted

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : e - t ⬝ᵥ d ≠ 0) {X Y Z : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "B" => E.baseChange w d e

local notation "H" => overDiagram S
local notation "T" => E.windowBaseChange w d e t ht

include ht in
private theorem windowId (M : E.Fibre w d e X)
    (α : ((H).map (𝟙 X).op.toLoc).toFunctor ⟶ 𝟭 ((H).obj (O X)))
    (a : (B (𝟙 X)).obj M ⟶ M) (ha : a.hom.iso.hom.hom = α.app M.obj.W.X) :
    (T (𝟙 X) M).hom ≫ α.app (window M t) = (Mod.Labelled.windowIso t a.hom).hom := by
  apply (cancel_mono (window M t).arrow).mp
  erw [Category.assoc, ← α.naturality (window M t).arrow,
    windowBaseChange_hom_arrow_assoc, Mod.Labelled.windowIso_hom_arrow, ha]
  rfl

include ht in
private theorem windowComp (f : X ⟶ Y) (g : Y ⟶ Z) (M : E.Fibre w d e Z)
    (α : ((H).map (f ≫ g).op.toLoc).toFunctor ≅
      ((H).map g.op.toLoc).toFunctor ⋙ ((H).map f.op.toLoc).toFunctor)
    (a : (B (f ≫ g)).obj M ⟶ (B f).obj ((B g).obj M))
    (ha : a.hom.iso.hom.hom = α.hom.app M.obj.W.X) :
    (T (f ≫ g) M).hom ≫ α.hom.app (window M t) =
      (Mod.Labelled.windowIso t a.hom).hom ≫ (T f ((B g).obj M)).hom ≫
        ((H).map f.op.toLoc).toFunctor.map ((T g M).hom) := by
  let _ := E.mono_window w d e t M (f ≫ g) ht
  have hm : Mono (((H).map f.op.toLoc).toFunctor.map
      (((H).map g.op.toLoc).toFunctor.map (window M t).arrow)) :=
    mono_of_mono_fac (α.inv.naturality (window M t).arrow)
  apply (cancel_mono (((H).map f.op.toLoc).toFunctor.map
      (((H).map g.op.toLoc).toFunctor.map (window M t).arrow))).mp
  erw [Category.assoc, ← α.hom.naturality (window M t).arrow,
    windowBaseChange_hom_arrow_assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    windowBaseChange_hom_arrow,
    windowBaseChange_hom_arrow, Mod.Labelled.windowIso_hom_arrow, ha]
  rfl

/-- The window comparison at the identity agrees with the unit
comparison of the filtered diagram. -/
@[reassoc] theorem windowNaturality_id (M : E.Fibre w d e X) :
    (T (𝟙 X) M).hom ≫ ((H).mapId ⟨op X⟩).hom.toNatTrans.app (window M t : ((H).obj (O X))) =
      (Mod.Labelled.windowIso t ((E.baseChangeId w d e X).hom.app M).hom).hom := by
  exact windowId E w d e t ht M
    ((H).mapId ⟨op X⟩).hom.toNatTrans ((E.baseChangeId w d e X).hom.app M)
    (E.baseChangeId_hom_app_hom w d e M)

/-- Recomputing a nonzero window along two successive maps is compatible
with the composition comparisons of the filtered and ambient diagrams. -/
@[reassoc] theorem windowNaturality_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : E.Fibre w d e Z) :
    (T (f ≫ g) M).hom ≫
        ((H).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app (window M t : ((H).obj (O Z))) =
      (Mod.Labelled.windowIso t ((E.baseChangeComp w d e f g).hom.app M).hom).hom ≫
        (T f ((B g).obj M)).hom ≫ ((H).map f.op.toLoc).toFunctor.map ((T g M).hom) := by
  exact windowComp E w d e t ht f g M
    (Cat.Hom.toNatIso ((H).mapComp g.op.toLoc f.op.toLoc))
    ((E.baseChangeComp w d e f g).hom.app M)
    (E.baseChangeComp_hom_app_hom w d e f g M)

local notation "N" => E.windowNaturality w d e t ht
local notation "W" => E.windowOnFibre w d e t

/-- The components of the bundled comparison respect the identity constraint. -/
theorem windowNaturality_hom_id (M : E.Fibre w d e X) :
    (N (𝟙 X)).hom.app M ≫ ((H).mapId ⟨op X⟩).hom.toNatTrans.app ((W X).obj M) =
      (W X).map ((E.baseChangeId w d e X).hom.app M) := by
  erw [windowNaturality_hom_app, windowFunctor_map, Category.assoc, Category.assoc,
    ((H).mapId ⟨op X⟩).hom.toNatTrans.naturality (eqToHom (windowFunctor_obj t M).symm),
    Category.assoc, windowNaturality_id_assoc]
  rfl

/-- The bundled comparison along a composite is obtained by whiskering and composing
the two comparisons and the composition constraints. -/
theorem windowNaturality_hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : E.Fibre w d e Z) :
    (N (f ≫ g)).hom.app M ≫
        ((H).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app ((W Z).obj M) =
      (W X).map ((E.baseChangeComp w d e f g).hom.app M) ≫
        (N f).hom.app ((B g).obj M) ≫ ((H).map f.op.toLoc).toFunctor.map ((N g).hom.app M) := by
  erw [windowNaturality_hom_app, windowNaturality_hom_app, windowNaturality_hom_app,
    windowFunctor_map]
  exact NatTrans.eqToHom_comp_map_conjugate
    (((H).map g.op.toLoc).toFunctor) (((H).map f.op.toLoc).toFunctor)
    (K := ((H).map (f ≫ g).op.toLoc).toFunctor) ((H).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans
    (windowFunctor_obj t M) (windowFunctor_obj t ((B g).obj M))
    (windowFunctor_obj t ((B (f ≫ g)).obj M))
    (windowFunctor_obj t ((B f).obj ((B g).obj M))) _ _ _ _
    (E.windowNaturality_comp w d e t ht f g M)

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
