/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # The scalar action on labelled module objects -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] (V : Mod Y.Modules A)

/-- A global scalar acts linearly for the algebra action. -/
def moduleScalar (r : Γ(Y, ⊤)) : V ⟶ V :=
  Mod.Hom.mk' (V.X.globalSectionsSmul r) (by
    change _ = A ◁ V.X.globalSectionsSmul r ≫ _
    rw [whiskerLeft_globalSectionsSmul, globalSectionsSmul_naturality])

@[simp] theorem moduleScalar_hom (r : Γ(Y, ⊤)) :
    (moduleScalar V r).hom = V.X.globalSectionsSmul r := by rfl

/-- Scalar units preserve every subobject. -/
theorem scalar_preserves {M : Y.Modules} (U : Subobject M) (g : M ≅ M)
    (u : Γ(Y, ⊤)ˣ) (hu : g.hom = M.globalSectionsSmul u) :
    Subobject.mapIsoToOrderIso g U = U := by
  rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.mk_arrow U, Subobject.map_mk,
    Subobject.mk_arrow]
  refine Subobject.mk_eq_of_comm _ (asIso ((U : Y.Modules).globalSectionsSmul u)) ?_
  rw [hu]
  exact globalSectionsSmul_naturality U.arrow _

variable {I G : Type*} (P : ObjectProperty (Mod.Labelled I G A)) (M : P.FullSubcategory)

private def scalarIso (u : Γ(Y, ⊤)ˣ) : M ≅ M := by
  let g : M.obj.W ≅ M.obj.W :=
    { hom := moduleScalar M.obj.W u
      inv := moduleScalar M.obj.W ↑u⁻¹
      hom_inv_id := Mod.hom_ext _ _ (globalSectionsSmul_units_comp_inv _ u)
      inv_hom_id := Mod.hom_ext _ _ (globalSectionsSmul_units_inv_comp _ u) }
  exact P.isoMk ((Groupoid.isoEquivHom M.obj M.obj).symm
    ⟨g, fun i n ↦ scalar_preserves (M.obj.step i n) _ u rfl⟩)

private theorem aut_ext {a b : Aut M}
    (h : a.asIso.hom.hom.iso.hom.hom = b.asIso.hom.hom.iso.hom.hom) : a = b :=
  Aut.ext (Iso.ext (P.hom_ext (Mod.Labelled.hom_ext (Iso.ext (Mod.hom_ext _ _ h)))))

/-- Scalar units act on every labelled module, for any full subgroupoid. -/
def labelledScalars : Γ(Y, ⊤)ˣ →* Aut M where
  toFun u := .of (scalarIso P M u)
  map_one' := aut_ext P M (globalSectionsSmul_one _)
  map_mul' u v := aut_ext P M (globalSectionsSmul_mul M.obj.W.X u v)

@[simp] theorem labelledScalars_hom (u : Γ(Y, ⊤)ˣ) :
    (labelledScalars P M u).asIso.hom.hom.iso.hom.hom = M.obj.W.X.globalSectionsSmul u := by rfl

/-- Scalars commute with all arrows in the subgroupoid. -/
@[reassoc] theorem labelledScalars_naturality {N : P.FullSubcategory}
    (a : M ⟶ N) (u : Γ(Y, ⊤)ˣ) :
    (labelledScalars P M u).asIso.hom ≫ a = a ≫ (labelledScalars P N u).asIso.hom := by
  apply P.hom_ext
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  exact globalSectionsSmul_naturality a.hom.iso.hom.hom _

end AlgebraicGeometry.Scheme.Modules
