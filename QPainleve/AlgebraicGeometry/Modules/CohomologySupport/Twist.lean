/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Tensor
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Cutting cohomology support by a section -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) (N : X.Modules)

variable (s : 𝟙_ X.Modules ⟶ N)

/-- Tensoring by the section as a natural transformation. -/
def twistBySection : 𝟭 X.Modules ⟶ tensorLeft N :=
  (leftUnitorNatIso X.Modules).inv ≫ (tensoringLeft X.Modules).map s

@[reassoc]
lemma twistBySection_app (M : X.Modules) :
    (twistBySection N s).app M = (λ_ M).inv ≫ s ▷ M := by rfl

/-- The section acts invertibly on a stalk if it trivializes the target there or the
coefficient stalk vanishes. -/
lemma isIso_linearStalkFunctor_map_twistBySection_app (M : X.Modules)
    (h : IsIso ((linearStalkFunctor x).map s) ∨ IsZero ((linearStalkFunctor x).obj M)) :
    IsIso ((linearStalkFunctor x).map ((twistBySection N s).app M)) := by
  rw [twistBySection_app, Functor.map_comp, isIso_comp_left_iff, ← tensorHom_id,
    ← isIso_comp_left_iff (linearStalkTensorIso x (𝟙_ X.Modules) M).inv,
    linearStalkTensorIso_inv_naturality, isIso_comp_right_iff,
    (linearStalkFunctor x).map_id, tensorHom_id]
  rcases h with h | h
  · infer_instance
  · exact ((tensorLeft _).map_isZero h).isIso ((tensorLeft _).map_isZero h) _

variable [PreservesFiniteLimits (tensorLeft N)] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules)

private lemma isIso_stalk_mapDerivedCategory_twistBySection
    [HasDerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))]
    (h : IsIso ((linearStalkFunctor x).map s) ∨ x ∉ cohomologySupport K) :
    IsIso ((linearStalkFunctor x).mapDerivedCategory.map
      ((NatTrans.mapDerivedCategory (twistBySection N s)).app K)) := by
  rw [DerivedCategory.isIso_iff]
  intro i
  apply (NatIso.isIso_map_iff
    ((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i)
    ((NatTrans.mapDerivedCategory (twistBySection N s)).app K)).mpr
  simp only [Functor.comp_map]
  rw [← isIso_comp_right_iff _ ((linearStalkFunctor x).map
    (((tensorLeft N).mapDerivedCategoryCompHomologyFunctorIso i).hom.app K)),
    ← Functor.map_comp, NatTrans.homologyFunctor_map_mapDerivedCategory_app, Functor.map_comp,
    isIso_comp_left_iff]
  apply isIso_linearStalkFunctor_map_twistBySection_app
  apply h.imp_right
  intro hx
  rw [notMem_cohomologySupport_iff, Functor.isZero_mapDerivedCategory_obj_iff] at hx
  exact hx i

/-- Multiplication by a section on the unbounded derived category. -/
def derivedTwistBySection :
    𝟭 (DerivedCategory X.Modules) ⟶ (tensorLeft N).mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (twistBySection N s)

@[reassoc]
lemma derivedTwistBySection_app :
    (derivedTwistBySection N s).app K =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app K ≫
        (NatTrans.mapDerivedCategory (twistBySection N s)).app K := by rfl

/-- For an unbounded complex, the cone of tensoring by a section is
supported on the original cohomology support outside the invertibility locus of the section. -/
theorem cohomologySupport_obj₃_subset_of_derivedTwistBySection
    {Z : DerivedCategory X.Modules} {g : (tensorLeft N).mapDerivedCategory.obj K ⟶ Z}
    {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((derivedTwistBySection N s).app K) g δ ∈ distTriang _) :
    cohomologySupport Z ⊆ cohomologySupport K \ {x | IsIso ((linearStalkFunctor x).map s)} := by
  intro x hx
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  by_contra ht
  apply (notMem_cohomologySupport_obj₃_iff hT x).mpr _ hx
  simp only [Triangle.mk_mor₁, derivedTwistBySection_app, Functor.map_comp,
    isIso_comp_left_iff]
  apply isIso_stalk_mapDerivedCategory_twistBySection
  change ¬ (_ ∧ ¬ _) at ht
  tauto

end AlgebraicGeometry.Scheme.Modules
