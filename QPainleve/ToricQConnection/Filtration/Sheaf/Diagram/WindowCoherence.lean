/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.WindowComparison

/-! # The pseudonatural family of positive windows -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : 0 < e - t ⬝ᵥ d) {X Y Z : C}

local notation "P" => E.filtered w d e
local notation "B" => E.baseChange w d e

local notation "H" => overDiagram S
local notation "T" => E.windowNaturality w d e t ht

include ht in
private theorem windowId (M : E.Fibre w d e X)
    (α : pullback (S.map (𝟙 X)) ⟶ 𝟭 (S.obj X).Modules)
    (a : (B (𝟙 X)).obj M ⟶ M) (ha : a.hom.iso.hom.hom = α.app M.obj.W.X) :
    (T (𝟙 X)).hom.app M ≫ α.app (window M t) = (windowIso t a).hom := by
  apply (cancel_mono (window M t).arrow).mp
  erw [Category.assoc, ← α.naturality (window M t).arrow, windowNaturality_hom_app,
    windowBaseChange_hom_arrow_assoc, windowIso_hom_arrow, ha]
  rfl

include ht in
private theorem windowComp (f : X ⟶ Y) (g : Y ⟶ Z) (M : E.Fibre w d e Z)
    (α : pullback (S.map (f ≫ g)) ≅ pullback (S.map g) ⋙ pullback (S.map f))
    (a : (B (f ≫ g)).obj M ⟶ (B f).obj ((B g).obj M))
    (ha : a.hom.iso.hom.hom = α.hom.app M.obj.W.X) :
    (T (f ≫ g)).hom.app M ≫ α.hom.app (window M t) =
      (windowIso t a).hom ≫ (T f).hom.app ((B g).obj M) ≫
        (pullback (S.map f)).map ((T g).hom.app M) := by
  let _ := E.mono_window w d e t M (f ≫ g) ht
  have hm : Mono ((pullback (S.map f)).map ((pullback (S.map g)).map (window M t).arrow)) :=
    mono_of_mono_fac (α.inv.naturality (window M t).arrow)
  apply (cancel_mono ((pullback (S.map f)).map ((pullback (S.map g)).map (window M t).arrow))).mp
  erw [Category.assoc, ← α.hom.naturality (window M t).arrow, windowNaturality_hom_app,
    windowBaseChange_hom_arrow_assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    windowNaturality_hom_app, windowNaturality_hom_app, windowBaseChange_hom_arrow,
    windowBaseChange_hom_arrow, windowIso_hom_arrow, ha]
  rfl

/-- The window comparison at the identity agrees with the unit
comparison of the filtered diagram. -/
theorem windowNaturality_id (M : E.Fibre w d e X) :
    (T (𝟙 X)).hom.app M ≫ ((H).mapId ⟨op X⟩).hom.toNatTrans.app (window M t : (S.obj X).Modules) =
      (windowIso t (((P).mapId ⟨op X⟩).hom.toNatTrans.app M)).hom := by
  exact windowId E w d e t ht M
    ((H).mapId ⟨op X⟩).hom.toNatTrans (((P).mapId ⟨op X⟩).hom.toNatTrans.app M)
    (E.filtered_mapId_hom w d e M)

/-- Recomputing a positive window along two successive maps is compatible
with the composition comparisons of the filtered and ambient diagrams. -/
theorem windowNaturality_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : E.Fibre w d e Z) :
    (T (f ≫ g)).hom.app M ≫
        ((H).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app (window M t : (S.obj Z).Modules) =
      (windowIso t (((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M)).hom ≫
        (T f).hom.app ((B g).obj M) ≫ (pullback (S.map f)).map ((T g).hom.app M) := by
  exact windowComp E w d e t ht f g M
    (Cat.Hom.toNatIso ((H).mapComp g.op.toLoc f.op.toLoc))
    (((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M)
    (E.filtered_mapComp_hom w d e f g M)

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
