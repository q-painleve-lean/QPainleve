/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections

/-! # Tensor products of linear stalks -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X)

/-- The stalk of the tensor product is the tensor product of the linear stalks. -/
def linearStalkTensorIso (M N : X.Modules) :
    (linearStalkFunctor x).obj (M ⊗ N) ≅
      (linearStalkFunctor x).obj M ⊗ (linearStalkFunctor x).obj N :=
  (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).toModuleIso

theorem linearStalkTensorIso_hom (M N : X.Modules) :
    (linearStalkTensorIso x M N).hom =
      (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).toModuleIso.hom := by rfl

theorem linearStalkTensorIso_inv (M N : X.Modules) :
    (linearStalkTensorIso x M N).inv =
      (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).toModuleIso.inv := by rfl

open scoped TensorProduct

/-- On a pure tensor of sections the comparison takes germs in each factor. -/
@[simp] theorem linearStalkTensorIso_hom_germ_tmulRight (M N : X.Modules)
    {U : X.Opens} (hx : x ∈ U) (s : Γ(M, U)) (t : Γ(N, U)) :
    (linearStalkTensorIso x M N).hom ((M ⊗ N).presheaf.germ U x hx (tmulRight M t s)) =
      M.presheaf.germ U x hx s ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx t :=
  tensorStalkEquiv_germ_tmulRight M s t hx

/-- The inverse comparison sends a tensor of germs to the germ of a tensor. -/
@[simp] theorem linearStalkTensorIso_inv_tmul_germ (M N : X.Modules)
    {U : X.Opens} (hx : x ∈ U) (s : Γ(M, U)) (t : Γ(N, U)) :
    (linearStalkTensorIso x M N).inv
        (M.presheaf.germ U x hx s ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx t) =
      (M ⊗ N).presheaf.germ U x hx (tmulRight M t s) := by
  erw [← linearStalkTensorIso_hom_germ_tmulRight x M N hx s t, Iso.hom_inv_id_apply]

/-- The tensor comparison on stalks is natural in both sheaf arguments. -/
@[reassoc]
lemma linearStalkTensorIso_inv_naturality {M N M' N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') :
    (linearStalkTensorIso x M N).inv ≫ (linearStalkFunctor x).map (f ⊗ₘ g) =
      ((linearStalkFunctor x).map f ⊗ₘ (linearStalkFunctor x).map g) ≫
        (linearStalkTensorIso x M' N').inv := by
  erw [linearStalkTensorIso_inv, linearStalkTensorIso_inv,
    ← SheafOfModules.stalkFunctorTensorIso_inv_app,
    ← SheafOfModules.stalkFunctorTensorIso_inv_app]
  exact ((SheafOfModules.stalkFunctorTensorIso X.sheaf x).inv.naturality
    (show (M, N) ⟶ (M', N') from (f, g))).symm

@[reassoc]
lemma linearStalkTensorIso_hom_naturality {M N M' N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') :
    (linearStalkFunctor x).map (f ⊗ₘ g) ≫ (linearStalkTensorIso x M' N').hom =
      (linearStalkTensorIso x M N).hom ≫
        ((linearStalkFunctor x).map f ⊗ₘ (linearStalkFunctor x).map g) := by
  rw [← cancel_epi (linearStalkTensorIso x M N).inv,
    linearStalkTensorIso_inv_naturality_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

variable (N : X.Modules) (s : Γ(N, ⊤))

/-- The section acts invertibly on a stalk if it trivializes the target there or the
coefficient stalk vanishes. -/
lemma isIso_linearStalkFunctor_map_tensorWithSection (M : X.Modules)
    (h : IsIso ((linearStalkFunctor x).map (N.unitHomEquivTop.symm s)) ∨
      IsZero ((linearStalkFunctor x).obj M)) :
    IsIso ((linearStalkFunctor x).map (M.tensorWithSection s)) := by
  erw [tensorWithSection_def, Functor.map_comp, isIso_comp_left_iff, ← id_tensorHom,
    ← isIso_comp_left_iff (linearStalkTensorIso x M (𝟙_ X.Modules)).inv,
    linearStalkTensorIso_inv_naturality, isIso_comp_right_iff,
    (linearStalkFunctor x).map_id, id_tensorHom]
  rcases h with h | h
  · infer_instance
  · exact ((tensorRight _).map_isZero h).isIso ((tensorRight _).map_isZero h) _

end AlgebraicGeometry.Scheme.Modules
