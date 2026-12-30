/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Tensor
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Cutting cohomology support by a section of a line bundle -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory
open TauCeti.AlgebraicGeometry

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) (L : InvertibleSheaf X)

variable (s : 𝟙_ X.Modules ⟶ L.obj)

/-- Tensoring by the section as a natural transformation. -/
def twistBySection : 𝟭 X.Modules ⟶ tensorLeft L.obj :=
  (leftUnitorNatIso X.Modules).inv ≫ (tensoringLeft X.Modules).map s

@[reassoc]
lemma twistBySection_app (M : X.Modules) :
    (twistBySection L s).app M = (λ_ M).inv ≫ s ▷ M := by rfl

/-- The section acts invertibly on a stalk if it trivializes the line there or the
coefficient stalk vanishes. -/
lemma isIso_linearStalkFunctor_map_twistBySection_app (M : X.Modules)
    (h : IsIso ((linearStalkFunctor x).map s) ∨ IsZero ((linearStalkFunctor x).obj M)) :
    IsIso ((linearStalkFunctor x).map ((twistBySection L s).app M)) := by
  rw [twistBySection_app, Functor.map_comp, isIso_comp_left_iff, ← tensorHom_id,
    ← isIso_comp_left_iff (linearStalkTensorIso x (𝟙_ X.Modules) M).inv,
    linearStalkTensorIso_inv_naturality, isIso_comp_right_iff,
    (linearStalkFunctor x).map_id, tensorHom_id]
  rcases h with h | h
  · infer_instance
  · exact ((tensorLeft _).map_isZero h).isIso ((tensorLeft _).map_isZero h) _

variable [HasDerivedCategory.{w} X.Modules] (K : DerivedCategory X.Modules)

private lemma isIso_stalk_mapDerivedCategory_twistBySection
    [HasDerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))]
    (h : IsIso ((linearStalkFunctor x).map s) ∨ x ∉ cohomologySupport K) :
    IsIso ((linearStalkFunctor x).mapDerivedCategory.map
      ((NatTrans.mapDerivedCategory (twistBySection L s)).app K)) := by
  rw [DerivedCategory.isIso_iff]
  intro i
  apply (NatIso.isIso_map_iff
    ((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i)
    ((NatTrans.mapDerivedCategory (twistBySection L s)).app K)).mpr
  simp only [Functor.comp_map]
  rw [← isIso_comp_right_iff _ ((linearStalkFunctor x).map
    (((tensorLeft L.obj).mapDerivedCategoryCompHomologyFunctorIso i).hom.app K)),
    ← Functor.map_comp, NatTrans.homologyFunctor_map_mapDerivedCategory_app, Functor.map_comp,
    isIso_comp_left_iff]
  apply isIso_linearStalkFunctor_map_twistBySection_app
  apply h.imp_right
  intro hx
  rw [notMem_cohomologySupport_iff, Functor.isZero_mapDerivedCategory_obj_iff] at hx
  exact hx i

/-- Multiplication by a section on the unbounded derived category. -/
def derivedTwistBySection :
    𝟭 (DerivedCategory X.Modules) ⟶ (tensorLeft L.obj).mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (twistBySection L s)

@[reassoc]
lemma derivedTwistBySection_app :
    (derivedTwistBySection L s).app K =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app K ≫
        (NatTrans.mapDerivedCategory (twistBySection L s)).app K := by rfl

/-- For an unbounded complex, the cone of tensoring by a section of a line bundle is
supported on the original cohomology support outside the invertibility locus of the section. -/
theorem cohomologySupport_obj₃_subset_of_derivedTwistBySection
    {Z : DerivedCategory X.Modules} {g : (tensorLeft L.obj).mapDerivedCategory.obj K ⟶ Z}
    {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((derivedTwistBySection L s).app K) g δ ∈ distTriang _) :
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
