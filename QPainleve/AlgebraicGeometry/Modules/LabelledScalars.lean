/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import QPainleve.AlgebraicGeometry.Modules.Scalar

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
    { hom := moduleScalar M.obj.W u
      inv := moduleScalar M.obj.W ↑u⁻¹
      hom_inv_id := Mod.hom_ext _ _ (by
        erw [Mod.comp_hom, moduleScalar_hom, moduleScalar_hom, Mod.id_hom]
        exact globalSectionsSmul_units_comp_inv _ u)
      inv_hom_id := Mod.hom_ext _ _ (by
        erw [Mod.comp_hom, moduleScalar_hom, moduleScalar_hom, Mod.id_hom]
        exact globalSectionsSmul_units_inv_comp _ u) }
  exact P.isoMk ((Groupoid.isoEquivHom M.obj M.obj).symm
    ⟨g, fun i n ↦ scalar_preserves (M.obj.step i n) _ u (moduleScalar_hom _ _)⟩)

private theorem aut_ext {a b : Aut M}
    (h : a.asIso.hom.hom.iso.hom.hom = b.asIso.hom.hom.iso.hom.hom) : a = b :=
  Aut.ext (Iso.ext (P.hom_ext (Mod.Labelled.hom_ext (Iso.ext (Mod.hom_ext _ _ h)))))

/-- Scalar units act on every labelled module, for any full subgroupoid. -/
def labelledScalars : Γ(Y, ⊤)ˣ →* Aut M where
  toFun u := .of (scalarIso P M u)
  map_one' := aut_ext P M (by
    change (moduleScalar M.obj.W (1 : Γ(Y, ⊤))).hom = 𝟙 _
    rw [moduleScalar_hom, globalSectionsSmul_one])
  map_mul' u v := aut_ext P M (by
    change (moduleScalar M.obj.W (↑u * ↑v)).hom =
      (moduleScalar M.obj.W v).hom ≫ (moduleScalar M.obj.W u).hom
    simp only [moduleScalar_hom, globalSectionsSmul_mul])

@[simp] theorem labelledScalars_hom (u : Γ(Y, ⊤)ˣ) :
    (labelledScalars P M u).asIso.hom.hom.iso.hom.hom = M.obj.W.X.globalSectionsSmul u :=
  moduleScalar_hom M.obj.W u

/-- Scalars commute with all arrows in the subgroupoid. -/
@[reassoc] theorem labelledScalars_naturality {N : P.FullSubcategory}
    (a : M ⟶ N) (u : Γ(Y, ⊤)ˣ) :
    (labelledScalars P M u).asIso.hom ≫ a = a ≫ (labelledScalars P N u).asIso.hom := by
  apply P.hom_ext
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  change (labelledScalars P M u).asIso.hom.hom.iso.hom.hom ≫ a.hom.iso.hom.hom =
    a.hom.iso.hom.hom ≫ (labelledScalars P N u).asIso.hom.hom.iso.hom.hom
  rw [labelledScalars_hom, labelledScalars_hom, globalSectionsSmul_naturality]

end AlgebraicGeometry.Scheme.Modules
