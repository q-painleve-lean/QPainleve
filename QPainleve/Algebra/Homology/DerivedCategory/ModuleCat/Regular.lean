/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-! # The regular module represents graded cohomology -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe w v u

namespace DerivedCategory

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Linear form of the comparison between maps from a projective stalk and cohomology. -/
def homFromProjectiveSingleLinearEquiv (k : Type*) [CommRing k] [Linear k C]
    (P : C) [Projective P] (K : DerivedCategory C) (n : ℤ) :
    ((singleFunctor C n).obj P ⟶ K) ≃ₗ[k] (P ⟶ (homologyFunctor C n).obj K) where
  __ := TauCeti.homFromProjectiveSingleAddEquiv P K n
  map_smul' a f := by
    change TauCeti.homFromProjectiveSingleAddEquiv P K n (a • f) =
      a • TauCeti.homFromProjectiveSingleAddEquiv P K n f
    simp only [TauCeti.homFromProjectiveSingleAddEquiv_apply, Functor.map_smul,
      Linear.comp_smul]

lemma homFromProjectiveSingleLinearEquiv_apply (k : Type*) [CommRing k] [Linear k C]
    (P : C) [Projective P] (K : DerivedCategory C) (n : ℤ)
    (f : (singleFunctor C n).obj P ⟶ K) :
    homFromProjectiveSingleLinearEquiv k P K n f =
      (singleFunctorCompHomologyFunctorIso C n).inv.app P ≫ (homologyFunctor C n).map f :=
  TauCeti.homFromProjectiveSingleAddEquiv_apply P K n f

end

variable {k : Type u} [CommRing k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- Evaluation at one identifies maps from the regular stalk to a shift with cohomology. -/
def homFromRegularShiftLinearEquiv (K : DerivedCategory (ModuleCat.{u} k)) (n : ℤ) :
    ((singleFunctor _ 0).obj (ModuleCat.of k k) ⟶ K⟦n⟧) ≃ₗ[k]
      (homologyFunctor (ModuleCat.{u} k) n).obj K :=
  (homFromProjectiveSingleLinearEquiv k (ModuleCat.of k k) (K⟦n⟧) 0).trans
    ((ModuleCat.homSelfLinearEquiv k _).trans
      (((homologyFunctor _ 0).isoShift n).app K).toLinearEquiv)

/-- The comparison takes degree-zero cohomology and evaluates at one. -/
lemma homFromRegularShiftLinearEquiv_apply (K : DerivedCategory (ModuleCat.{u} k)) (n : ℤ)
    (g : (singleFunctor _ 0).obj (ModuleCat.of k k) ⟶ K⟦n⟧) :
    homFromRegularShiftLinearEquiv K n g =
      (((homologyFunctor _ 0).isoShift n).hom.app K)
        (((singleFunctorCompHomologyFunctorIso _ 0).inv.app (ModuleCat.of k k) ≫
          (homologyFunctor _ 0).map g).hom (1 : k)) := by
  rw [← TauCeti.homFromProjectiveSingleAddEquiv_apply]
  rw [← ModuleCat.homSelfLinearEquiv_apply (S := k)]
  rfl

/-- The inverse lifts the cyclic map determined by the given cohomology class. -/
lemma homFromRegularShiftLinearEquiv_symm_apply (K : DerivedCategory (ModuleCat.{u} k))
    (n : ℤ) (x : (homologyFunctor (ModuleCat.{u} k) n).obj K) :
    (homFromRegularShiftLinearEquiv K n).symm x =
      (TauCeti.homFromProjectiveSingleAddEquiv (ModuleCat.of k k) (K⟦n⟧) 0).symm
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          ((((homologyFunctor _ 0).isoShift n).inv.app K) x))) := by
  rw [← ModuleCat.homSelfLinearEquiv_symm_apply (S := k)]
  rfl

variable {K L : DerivedCategory (ModuleCat.{u} k)}

/-- Postcomposition by a shifted morphism induces the cohomology map. -/
@[simp]
lemma homFromRegularShiftLinearEquiv_naturality (f : K ⟶ L) (n : ℤ)
    (g : (singleFunctor _ 0).obj (ModuleCat.of k k) ⟶ K⟦n⟧) :
    homFromRegularShiftLinearEquiv L n (g ≫ f⟦n⟧') =
      (homologyFunctor _ n).map f (homFromRegularShiftLinearEquiv K n g) := by
  have h := (homologyFunctor _ 0).isoShift_hom_naturality n f
  simp only [homFromRegularShiftLinearEquiv_apply, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) _

/-- Lifting a cohomology class commutes with postcomposition. -/
lemma homFromRegularShiftLinearEquiv_symm_naturality (f : K ⟶ L) (n : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} k) n).obj K) :
    (homFromRegularShiftLinearEquiv L n).symm ((homologyFunctor _ n).map f x) =
      (homFromRegularShiftLinearEquiv K n).symm x ≫ f⟦n⟧' := by
  apply (homFromRegularShiftLinearEquiv L n).injective
  simp

end DerivedCategory
