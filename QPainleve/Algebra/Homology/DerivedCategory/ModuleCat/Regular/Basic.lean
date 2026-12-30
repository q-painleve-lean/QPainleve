/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import QPainleve.Algebra.Homology.DerivedCategory.HomFromProjective.Linear

/-! # The regular module represents graded cohomology -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped ModuleCat.Algebra

universe w u

namespace DerivedCategory

variable (k : Type*) [CommRing k] {R : Type u} [Ring R] [Algebra k R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Evaluation at one identifies maps from the regular stalk to a shift with cohomology. -/
def homFromRegularShiftLinearEquiv (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    ((singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ K⟦n⟧) ≃ₗ[k]
      (homologyFunctor (ModuleCat.{u} R) n).obj K :=
  (homFromProjectiveSingleLinearEquiv k (ModuleCat.of R R) (K⟦n⟧) 0).trans
    ((ModuleCat.homSelfLinearEquiv k _).trans
      ((((homologyFunctor _ 0).isoShift n).app K).toLinearEquiv.restrictScalars k))

/-- The comparison takes degree-zero cohomology and evaluates at one. -/
lemma homFromRegularShiftLinearEquiv_apply (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (g : (singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ K⟦n⟧) :
    homFromRegularShiftLinearEquiv k K n g =
      (((homologyFunctor _ 0).isoShift n).hom.app K)
        (((singleFunctorCompHomologyFunctorIso _ 0).inv.app (ModuleCat.of R R) ≫
          (homologyFunctor _ 0).map g).hom (1 : R)) := by
  rw [← homFromProjectiveSingleLinearEquiv_apply k]
  rw [← ModuleCat.homSelfLinearEquiv_apply (S := k)]
  rfl

/-- The inverse lifts the cyclic map determined by the given cohomology class. -/
lemma homFromRegularShiftLinearEquiv_symm_apply (K : DerivedCategory (ModuleCat.{u} R))
    (n : ℤ) (x : (homologyFunctor (ModuleCat.{u} R) n).obj K) :
    (homFromRegularShiftLinearEquiv k K n).symm x =
      (homFromProjectiveSingleLinearEquiv k (ModuleCat.of R R) (K⟦n⟧) 0).symm
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R _
          ((((homologyFunctor _ 0).isoShift n).inv.app K) x))) := by
  rw [← ModuleCat.homSelfLinearEquiv_symm_apply (S := k)]
  rfl

variable {K L : DerivedCategory (ModuleCat.{u} R)}

/-- Postcomposition by a shifted morphism induces the cohomology map. -/
@[simp]
lemma homFromRegularShiftLinearEquiv_naturality (f : K ⟶ L) (n : ℤ)
    (g : (singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ K⟦n⟧) :
    homFromRegularShiftLinearEquiv k L n (g ≫ f⟦n⟧') =
      (homologyFunctor _ n).map f (homFromRegularShiftLinearEquiv k K n g) := by
  have h := (homologyFunctor _ 0).isoShift_hom_naturality n f
  simp only [homFromRegularShiftLinearEquiv_apply, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) _

/-- Lifting a cohomology class commutes with postcomposition. -/
lemma homFromRegularShiftLinearEquiv_symm_naturality (f : K ⟶ L) (n : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} R) n).obj K) :
    (homFromRegularShiftLinearEquiv k L n).symm ((homologyFunctor _ n).map f x) =
      (homFromRegularShiftLinearEquiv k K n).symm x ≫ f⟦n⟧' := by
  apply (homFromRegularShiftLinearEquiv k L n).injective
  simp

end DerivedCategory
