/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor
import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Transitions

/-! # Coherence isomorphisms for filtered base change

The fibre, transition and constraints all come from the same full subcategory.
The component formulas relate its comparisons to the filtered diagram and
compute their underlying morphisms of sheaves.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ) {X Y Z : C}

local notation "F" => E.Fibre w d e
local notation "B" => E.baseChange w d e
local notation "P" => E.filtered w d e
local notation "H" => overDiagram S

/-- The unit constraint identifies base change along an identity with the identity functor. -/
def baseChangeId (X : C) : B (𝟙 X) ≅ 𝟭 (F X) :=
  (E.property w d e).mapId ⟨op X⟩

/-- The composition constraint identifies base change along a composite with successive
base changes in reverse order. -/
def baseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) : B (f ≫ g) ≅ B g ⋙ B f :=
  (E.property w d e).mapComp g.op.toLoc f.op.toLoc

/-- The forward unit comparison is the corresponding component of the filtered diagram. -/
theorem baseChangeId_hom_app (M : F X) :
    (E.baseChangeId w d e X).hom.app M =
      ((P).mapId ⟨op X⟩).hom.toNatTrans.app M := (rfl)

/-- On underlying modules the forward unit comparison is the sheaf pullback constraint. -/
@[simp] theorem baseChangeId_hom_app_hom (M : F X) :
    ((E.baseChangeId w d e X).hom.app M).hom.iso.hom.hom =
      ((H).mapId ⟨op X⟩).hom.toNatTrans.app M.obj.W.X := by
  exact E.filtered_mapId_hom w d e M

/-- The inverse unit comparison is the corresponding component of the filtered diagram. -/
theorem baseChangeId_inv_app (M : F X) :
    (E.baseChangeId w d e X).inv.app M =
      ((P).mapId ⟨op X⟩).inv.toNatTrans.app M := (rfl)

/-- On underlying modules the inverse unit comparison is the sheaf pullback constraint. -/
@[simp] theorem baseChangeId_inv_app_hom (M : F X) :
    ((E.baseChangeId w d e X).inv.app M).hom.iso.hom.hom =
      ((H).mapId ⟨op X⟩).inv.toNatTrans.app M.obj.W.X := by
  exact E.filtered_mapId_inv w d e M

/-- The forward composition comparison is the corresponding component of the filtered diagram. -/
theorem baseChangeComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (E.baseChangeComp w d e f g).hom.app M =
      ((P).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M := (rfl)

/-- On underlying modules the forward composition comparison is the sheaf pullback constraint. -/
@[simp] theorem baseChangeComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    ((E.baseChangeComp w d e f g).hom.app M).hom.iso.hom.hom =
      ((H).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M.obj.W.X := by
  exact E.filtered_mapComp_hom w d e f g M

/-- The inverse composition comparison is the corresponding component of the filtered diagram. -/
theorem baseChangeComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    (E.baseChangeComp w d e f g).inv.app M =
      ((P).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M := (rfl)

/-- On underlying modules the inverse composition comparison is the sheaf pullback constraint. -/
@[simp] theorem baseChangeComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : F Z) :
    ((E.baseChangeComp w d e f g).inv.app M).hom.iso.hom.hom =
      ((H).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app M.obj.W.X := by
  exact E.filtered_mapComp_inv w d e f g M

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
