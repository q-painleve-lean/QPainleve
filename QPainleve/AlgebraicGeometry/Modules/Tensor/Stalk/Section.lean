/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Germ

/-! # Tensoring by a section on stalks -/

public noncomputable section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X) (D M : X.Modules)

local notation "R" => (X.presheaf.stalk p)

/-- Tensoring by a section acts on stalks by tensoring with its germ. -/
@[simp↓] theorem tensorStalkEquiv_stalkₗ_tensorWithSection (s : Γ(M, ⊤)) (x : D.presheaf.stalk p) :
    TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p
        ((tensorWithSection D s).stalkₗ p x) =
      x ⊗ₜ[R] M.presheaf.germ ⊤ p trivial s := by
  obtain ⟨U, hp, t, rfl⟩ := D.presheaf.exists_germ_eq x
  rw [Hom.stalkₗ_germ, tensorWithSection_app_apply, tensorStalkEquiv_germ_tmulRight,
    M.presheaf.germ_res_apply U.leTop p hp s]

@[simp] theorem stalkTensorRight_germ (s : Γ(M, ⊤)) :
    stalkTensorRight p D M (M.presheaf.germ ⊤ p trivial s) = (tensorWithSection D s).stalkₗ p := by
  ext w
  apply (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p).injective
  rw [tensorStalkEquiv_stalkTensorRight, tensorStalkEquiv_stalkₗ_tensorWithSection]

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- The base-linear map sending a global section to tensoring with its germ. -/
def stalkTensorWithSection :
    Γ(M, ⊤) →ₗ[k] D.presheaf.stalk p →ₗ[R] (D ⊗ M).presheaf.stalk p :=
  ((stalkTensorRight p D M).restrictScalars k).comp (M.globalGerm k p)

@[simp] theorem stalkTensorWithSection_apply (s : Γ(M, ⊤)) :
    stalkTensorWithSection p D M k s = (tensorWithSection D s).stalkₗ p := by
  change stalkTensorRight p D M (M.globalGerm k p s) = _
  rw [globalGerm_apply, stalkTensorRight_germ]

end AlgebraicGeometry.Scheme.Modules
