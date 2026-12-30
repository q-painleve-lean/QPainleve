/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Isomorphism
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence

/-! # Testing morphisms of exact functors and joint conservativity -/

public section

open CategoryTheory Limits

universe w w'

namespace CategoryTheory

/-- A jointly conservative family of exact functors induces a jointly
conservative family of functors on unbounded derived categories. -/
theorem JointlyReflectIsomorphisms.mapDerivedCategory
    {C I : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Abelian (D i)]
    [∀ i, HasDerivedCategory.{w'} (D i)] {F : ∀ i, C ⥤ D i}
    [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteColimits (F i)] (hF : JointlyReflectIsomorphisms F) :
    JointlyReflectIsomorphisms (fun i ↦ (F i).mapDerivedCategory) where
  isIso f hf := by
    refine (DerivedCategory.isIso_iff _ _).mpr fun n ↦ (hF.isIso_iff _).mpr fun i ↦ ?_
    exact ((F i).isIso_mapDerivedCategory_map_iff f).mp (hf i) n

/-- An additive equivalence induces an equivalence on unbounded derived categories. -/
instance Functor.isEquivalence_mapDerivedCategory
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [F.IsEquivalence] : F.mapDerivedCategory.IsEquivalence := by
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  exact F.asEquivalence.mapDerivedCategory.isEquivalence_functor

open CategoryTheory.NatTrans DerivedCategory

/-- Test an isomorphism-invariant arrow property on a complex representing X. -/
theorem MorphismProperty.mapDerivedCategory_app_iff
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
    (P : MorphismProperty (DerivedCategory B)) [P.RespectsIso]
    {L M : A ⥤ B} [L.Additive] [M.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (f : L ⟶ M) {K : CochainComplex A ℤ} {X : DerivedCategory A}
    (e : DerivedCategory.Q.obj K ≅ X) :
    P (f.mapDerivedCategory.app X) ↔
      P (DerivedCategory.Q.map ((f.mapHomologicalComplex (.up ℤ)).app K)) := by
  rw [P.arrow_mk_iso_iff (g := f.mapDerivedCategory.app (DerivedCategory.Q.obj K))
    (Arrow.isoMk (L.mapDerivedCategory.mapIso e.symm)
      (M.mapDerivedCategory.mapIso e.symm) (f.mapDerivedCategory.naturality e.inv)),
    mapDerivedCategory_app_Q_obj, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

open DerivedCategory in
/-- The transformation induced by a map of exact functors acts termwise on the
image of a complex through the homotopy category. -/
@[reassoc]
lemma NatTrans.mapDerivedCategory_app_Qh_obj_fac
    {C E : Type*} [Category* C] [Abelian C] [Category* E] [Abelian E]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} E]
    {S S' : C ⥤ E} [S.Additive] [S'.Additive]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [PreservesFiniteLimits S'] [PreservesFiniteColimits S']
    (σ : S ⟶ S') (K : HomotopyCategory C (.up ℤ)) :
    (NatTrans.mapDerivedCategory σ).app (Qh.obj K) ≫ S'.mapDerivedCategoryFactorsh.hom.app K =
      S.mapDerivedCategoryFactorsh.hom.app K ≫
        Qh.map ((NatTrans.mapHomotopyCategory σ _).app K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapDerivedCategoryFactorsh_hom_app,
    ← NatTrans.naturality_assoc, NatTrans.mapDerivedCategory_app_Q_obj]
  simp [Functor.mapHomotopyCategoryFactors_inv_app]
  rfl

end CategoryTheory
