/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import TauCeti.CategoryTheory.Triangulated.HomExact

/-! # Detecting cohomology by maps to an injective object in one degree -/

public section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

open TStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A complex concentrated strictly above degree `i` has no maps to an injective object
placed in degree `i`. -/
theorem to_singleFunctor_obj_eq_zero_of_isGE_of_injective {I : C} [Injective I]
    {K : DerivedCategory C} {i : ℤ} (f : K ⟶ (singleFunctor C i).obj I)
    (n : ℤ) (hn : i < n) [K.IsGE n] : f = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE n
  rw [← cancel_epi e.inv, comp_zero]
  exact to_singleFunctor_obj_eq_zero_of_injective _ n hn

/-- Morphisms to a single injective object are determined by cohomology in its degree. -/
noncomputable def homToInjectiveSingleAddEquiv (K : DerivedCategory C) (I : C)
    [Injective I] (i : ℤ) :
    (K ⟶ (singleFunctor C i).obj I) ≃+ ((homologyFunctor C i).obj K ⟶ I) := by
  let ι := (t.truncLTι (i + 1)).app K
  let p := Preadditive.leftComp ((singleFunctor C i).obj I) ι
  have hT := t.triangleLTGE_distinguished (i + 1) K
  have hp : Function.Bijective p := by
    constructor
    · exact Triangle.mor₁_comp_injective _ hT fun a ↦
        to_singleFunctor_obj_eq_zero_of_isGE_of_injective
          (K := (t.truncGE (i + 1)).obj K) a (i + 1) (by lia)
    · intro f
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f (by
        have := t.isGE_shift ((t.truncGE (i + 1)).obj K) (i + 1) (-1) (i + 2)
        exact to_singleFunctor_obj_eq_zero_of_isGE_of_injective
          (K := ((t.truncGE (i + 1)).obj K)⟦(-1 : ℤ)⟧) _ (i + 2) (by lia))
      exact ⟨g, hg.symm⟩
  have := isIso_homologyFunctor_map_truncLTι_app K (lt_add_one i)
  let e := asIso ((homologyFunctor C i).map ι)
  refine ((AddEquiv.ofBijective p hp).trans (homAddEquivOfIsLE I)).trans ?_
  exact AddEquiv.ofBijective (Preadditive.leftComp I e.inv) e.homFromEquiv.bijective

/-- The comparison sends a morphism to its map on cohomology. -/
@[simp] theorem homToInjectiveSingleAddEquiv_apply (K : DerivedCategory C) (I : C)
    [Injective I] (i : ℤ) (f : K ⟶ (singleFunctor C i).obj I) :
    homToInjectiveSingleAddEquiv K I i f =
      (homologyFunctor C i).map f ≫ (singleFunctorCompHomologyFunctorIso C i).hom.app I := by
  have := isIso_homologyFunctor_map_truncLTι_app K (lt_add_one i)
  let ι := (t.truncLTι (i + 1)).app K
  change inv ((homologyFunctor C i).map ι) ≫ homAddEquivOfIsLE I (ι ≫ f) = _
  rw [homAddEquivOfIsLE_apply, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]

variable (R : Type*) [Ring R] [Linear R C]

/-- Linear form of the cohomology comparison for a single injective. -/
noncomputable def homToInjectiveSingleLinearEquiv (K : DerivedCategory C) (I : C)
    [Injective I] (i : ℤ) :
    (K ⟶ (singleFunctor C i).obj I) ≃ₗ[R] ((homologyFunctor C i).obj K ⟶ I) where
  __ := homToInjectiveSingleAddEquiv K I i
  map_smul' r f := by
    change homToInjectiveSingleAddEquiv K I i (r • f) =
      r • homToInjectiveSingleAddEquiv K I i f
    rw [homToInjectiveSingleAddEquiv_apply, homToInjectiveSingleAddEquiv_apply,
      Functor.map_smul, Linear.smul_comp]

@[simp] theorem homToInjectiveSingleLinearEquiv_apply (K : DerivedCategory C) (I : C)
    [Injective I] (i : ℤ) (f : K ⟶ (singleFunctor C i).obj I) :
    homToInjectiveSingleLinearEquiv R K I i f =
      (homologyFunctor C i).map f ≫ (singleFunctorCompHomologyFunctorIso C i).hom.app I :=
  homToInjectiveSingleAddEquiv_apply K I i f

end DerivedCategory
