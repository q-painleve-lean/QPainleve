/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import QPainleve.AlgebraicGeometry.Modules.Scalar
import QPainleve.AlgebraicGeometry.Modules.Subobject.Scalar
import TauCeti.CategoryTheory.Endomorphism
import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-! # The scalar action on labelled module objects -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A]
variable {I G : Type*} (P : ObjectProperty (Mod.Labelled I G A)) (M : P.FullSubcategory)

private def scalarIso (u : Γ(Y, ⊤)ˣ) : M ≅ M := by
  let g : M.obj.W ≅ M.obj.W :=
    Mod.mkIso (asIso (M.obj.W.X.globalSectionsSmul u)) (by
      rw [asIso_hom, ← moduleScalar_hom M.obj.W]
      exact (moduleScalar M.obj.W u).isModHom.smul_hom)
  exact P.isoMk ((Groupoid.isoEquivHom M.obj M.obj).symm
    ⟨g, fun i n ↦ scalar_preserves (M.obj.step i n) _ u
      (by simp [g, Mod.mkIso_hom_hom])⟩)

private theorem scalarIso_hom (u : Γ(Y, ⊤)ˣ) :
    (scalarIso P M u).hom.hom.iso.hom.hom = M.obj.W.X.globalSectionsSmul u := by
  simp [scalarIso]

local notation "U" => P.ι ⋙ Mod.Labelled.forget ⋙ Mod.forget A

/-- Scalar units act on every labelled module, for any full subgroupoid. -/
def labelledScalars : Γ(Y, ⊤)ˣ →* Aut M where
  toFun u := .of (scalarIso P M u)
  map_one' := (U).mapAut_injective M (by
    apply Aut.ext
    apply Iso.ext
    change (scalarIso P M 1).hom.hom.iso.hom.hom = 𝟙 _
    rw [scalarIso_hom, Units.val_one, globalSectionsSmul_one])
  map_mul' u v := (U).mapAut_injective M (by
    apply Aut.ext
    apply Iso.ext
    change (scalarIso P M (u * v)).hom.hom.iso.hom.hom =
      (scalarIso P M v).hom.hom.iso.hom.hom ≫ (scalarIso P M u).hom.hom.iso.hom.hom
    simp only [scalarIso_hom, Units.val_mul, globalSectionsSmul_mul])

@[simp] theorem labelledScalars_hom (u : Γ(Y, ⊤)ˣ) :
    (labelledScalars P M u).asIso.hom.hom.iso.hom.hom = M.obj.W.X.globalSectionsSmul u :=
  scalarIso_hom P M u

/-- Scalars commute with all arrows in the subgroupoid. -/
@[reassoc] theorem labelledScalars_naturality {N : P.FullSubcategory}
    (a : M ⟶ N) (u : Γ(Y, ⊤)ˣ) :
    (labelledScalars P M u).asIso.hom ≫ a = a ≫ (labelledScalars P N u).asIso.hom := by
  apply (U).map_injective
  change (labelledScalars P M u).asIso.hom.hom.iso.hom.hom ≫ a.hom.iso.hom.hom =
    a.hom.iso.hom.hom ≫ (labelledScalars P N u).asIso.hom.hom.iso.hom.hom
  rw [labelledScalars_hom, labelledScalars_hom, globalSectionsSmul_naturality]

/-- The uniform action of global units, natural in the labelled module. -/
def labelledScalarAction : Γ(Y, ⊤)ˣ →* Aut (𝟭 P.FullSubcategory) where
  toFun u := .of (NatIso.ofComponents (fun M ↦ (labelledScalars P M u).asIso)
    (fun f ↦ (labelledScalars_naturality P _ f u).symm))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    ext M : 2
    change (labelledScalars P M 1).asIso.hom = 𝟙 M
    simp
  map_mul' u v := by
    apply Aut.ext
    apply Iso.ext
    ext M : 2
    change (labelledScalars P M (u * v)).asIso.hom =
      (labelledScalars P M v).asIso.hom ≫ (labelledScalars P M u).asIso.hom
    simp

@[simp] theorem labelledScalarAction_hom_app (u : Γ(Y, ⊤)ˣ) (V : P.FullSubcategory) :
    (labelledScalarAction P u).asIso.hom.app V = (labelledScalars P V u).asIso.hom := by rfl

@[simp] theorem labelledScalarAction_inv_app (u : Γ(Y, ⊤)ˣ) (V : P.FullSubcategory) :
    (labelledScalarAction P u).asIso.inv.app V = (labelledScalars P V u).asIso.inv := by rfl

@[simp] theorem evaluation_mapAut_comp_labelledScalarAction (V : P.FullSubcategory) :
    (((CategoryTheory.evaluation _ _).obj V).mapAut (𝟭 P.FullSubcategory)).comp
      (labelledScalarAction P) =
      labelledScalars P V := by rfl

end AlgebraicGeometry.Scheme.Modules
