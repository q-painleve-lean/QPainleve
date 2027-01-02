/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import QPainleve.CategoryTheory.Monoidal.Mod.Additive
import QPainleve.AlgebraicGeometry.Modules.Sections.Induction

/-! # Fibre operators on an affine base -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Action

variable {R S : CommRingCat.{u}} {A : (Spec R).Modules} [MonObj A]
    (W : Mod (Spec R).Modules A) (φ : R ⟶ S)

local notation "F" => pullback (Spec.map φ)
local notation "W'" => Functor.obj (Functor.mapMod (pullback (Spec.map φ)) A) W

/-- The canonical affine base-change map intertwines each section operator
with the action of the pulled-back section. -/
theorem semiconj_moduleSpecΓPullback_operator (c : 𝟙_ (Spec R).Modules ⟶ A) :
    let := φ.hom.toAlgebra
    Function.Semiconj (φ.moduleSpecΓPullback.app W.X).hom
      ((moduleSpecΓFunctor.map (Mod.operator W c)).hom.baseChange S)
      (moduleSpecΓFunctor.map (Mod.operator W' (ε F ≫ (F).map c))).hom := by
  intro alg x
  erw [operator_map]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (φ.moduleSpecΓPullback.naturality (Mod.operator W c))) x

/-- For a quasi-coherent algebra it suffices to check invariance under
the pulled-back sections. They generate the algebra of the new base
as a module even if the change of rings is not flat. -/
theorem forall_mem_invtSubmodule_iff_pullback [A.IsQuasicoherent]
    (V : Submodule S (moduleSpecΓFunctor.obj (W').X)) :
    (∀ b, V ∈ Module.End.invtSubmodule (moduleSpecΓFunctor.map (Mod.operator W' b)).hom) ↔
      ∀ c : 𝟙_ (Spec R).Modules ⟶ A, V ∈ Module.End.invtSubmodule
        (moduleSpecΓFunctor.map (Mod.operator W' (ε F ≫ (F).map c))).hom := by
  refine ⟨fun h _ ↦ h _, fun h b ↦ ?_⟩
  induction b using φ.pullback_section_induction (M := A) with
  | hadd a b ha hb =>
    rw [Mod.operator_add, Functor.map_add, ModuleCat.hom_add]
    exact fun _ hx ↦ V.add_mem (ha hx) (hb hx)
  | hsmul s c =>
    erw [operator_smul, Functor.map_comp, ModuleCat.hom_comp]
    intro x hx
    apply h c
    have hs : (moduleSpecΓFunctor.map
        ((W').X.globalSectionsSmul ((Scheme.ΓSpecIso S).inv s))).hom x = s • x := by
      apply (W').X.moduleSpecΓAddEquiv.injective
      erw [Hom.moduleSpecΓAddEquiv_naturality, globalSectionsSmul_app_top_apply,
        moduleSpecΓAddEquiv_smul]
    exact hs.symm ▸ V.smul_mem s hx

/-- When a quasi-coherent algebra is generated as a module by a family of
quasi-coherent subobjects, invariance of a submodule after any base change
can be tested on the generating summands alone. -/
theorem forall_mem_invtSubmodule_baseChange_iff_of_iSup_imageSubobject_eq_top
    [A.IsQuasicoherent] {J : Type*} {L : J → (Spec R).Modules}
    [∀ j, (L j).IsQuasicoherent] (ι : ∀ j, L j ⟶ A)
    (hι : ⨆ j, Limits.imageSubobject (ι j) = ⊤)
    (T : Type*) [Semiring T] [Algebra R T]
    (V : Submodule T (T ⊗[R] moduleSpecΓFunctor.obj W.X)) :
    (∀ c : 𝟙_ (Spec R).Modules ⟶ A,
      V ∈ Module.End.invtSubmodule ((moduleSpecΓFunctor.map (Mod.operator W c)).hom.baseChange T)) ↔
      ∀ (j : J) (a : 𝟙_ (Spec R).Modules ⟶ L j),
        V ∈ Module.End.invtSubmodule
          ((moduleSpecΓFunctor.map (Mod.operator W (a ≫ ι j))).hom.baseChange T) := by
  refine ⟨fun h j a ↦ h (a ≫ ι j), fun h c ↦ ?_⟩
  induction c using section_induction_of_iSup_imageSubobject_eq_top ι hι with
  | mem j a => exact h j a
  | zero =>
    simp only [Mod.operator_zero, Functor.map_zero, ModuleCat.hom_zero, LinearMap.baseChange_zero]
    exact fun _ _ ↦ V.zero_mem
  | add a b ha hb =>
    simp only [Mod.operator_add, Functor.map_add, ModuleCat.hom_add, LinearMap.baseChange_add]
    exact fun _ hx ↦ V.add_mem (ha hx) (hb hx)

end AlgebraicGeometry.Scheme.Modules.Filtration.Action
