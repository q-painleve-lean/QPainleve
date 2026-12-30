/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Complex
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Exact
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Basic

/-! # Right derived functors in squares with exact horizontal functors -/

public noncomputable section

open CategoryTheory TauCeti DerivedCategory CategoryTheory.Limits CategoryTheory.Functor

universe u v w u' v' w' a b c a' b' c'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    {E : Type a} [Category.{b} E] [Abelian E] [HasDerivedCategory.{c} E]
    {B : Type a'} [Category.{b'} B] [Abelian B] [HasDerivedCategory.{c'} B]

variable [HasKInjectiveResolutions C] [HasKInjectiveResolutions E]
    {F : C ⥤ D} [F.Additive] {G : E ⥤ B} [G.Additive]
    {S : C ⥤ E} [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    {T : D ⥤ B} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (e : F ⋙ T ≅ S ⋙ G)
    (hS : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((S.mapHomologicalComplex (.up ℤ)).obj I))

/-- Derive a commuting square across exact functors. The functor on the source
side must also carry K-injective complexes to K-injective complexes. -/
def NatIso.rightDerivedFunctorCompMapDerivedCategoryIso :
    F.rightDerivedFunctor ⋙ T.mapDerivedCategory ≅ S.mapDerivedCategory ⋙ G.rightDerivedFunctor :=
  (F.rightDerivedFunctorCompMapDerivedCategoryIso T).symm ≪≫
    NatIso.rightDerivedFunctor e ≪≫ S.rightDerivedFunctorCompIso G hS ≪≫
      isoWhiskerRight S.rightDerivedFunctorIsoMapDerivedCategory G.rightDerivedFunctor

/-- The derived comparison agrees with the given square after precomposition
with the canonical map into the right derived functor. -/
@[reassoc]
lemma NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_fac
    (K : HomotopyCategory C (.up ℤ)) :
    T.mapDerivedCategory.map (F.rightDerivedFunctorUnith.app K) ≫
        (NatIso.rightDerivedFunctorCompMapDerivedCategoryIso e hS).hom.app (Qh.obj K) =
      T.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ T)) (.up ℤ)).hom.app K) ≫
        Qh.map ((NatIso.mapHomotopyCategory e (.up ℤ)).hom.app K) ≫
        Qh.map ((mapHomotopyCategoryCompIso (Iso.refl (S ⋙ G)) (.up ℤ)).inv.app K) ≫
        G.rightDerivedFunctorUnith.app ((S.mapHomotopyCategory (.up ℤ)).obj K) ≫
        G.rightDerivedFunctor.map (S.mapDerivedCategoryFactorsh.inv.app K) := by
  simp only [NatIso.rightDerivedFunctorCompMapDerivedCategoryIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app]
  rw [comp_rightDerivedFunctorCompMapDerivedCategoryIso_inv_app_assoc,
    NatIso.comp_rightDerivedFunctor_hom_app_assoc,
    comp_rightDerivedFunctorCompIso_hom_app_assoc, ← Functor.map_comp,
    comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app]

/-- On the class of a complex, the middle map in the comparison is induced by
applying the original square in every degree. -/
@[reassoc]
lemma NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_quotient_fac
    (K : CochainComplex C ℤ) :
    T.mapDerivedCategory.map
        (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj K)) ≫
      (NatIso.rightDerivedFunctorCompMapDerivedCategoryIso e hS).hom.app
        (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      T.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      Qh.map ((HomotopyCategory.quotient _ _).map
        ((NatTrans.mapHomologicalComplex e.hom _).app K)) ≫
      G.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj
        ((S.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      G.rightDerivedFunctor.map
        (S.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient _ _).obj K)) := by
  rw [NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_fac]
  simp only [mapHomotopyCategoryCompIso_hom_app_quotient_obj,
    mapHomotopyCategoryCompIso_inv_app_quotient_obj, mapHomologicalComplexCompIso,
    NatIso.mapHomologicalComplex, Iso.refl_hom, Iso.refl_inv, NatTrans.mapHomologicalComplex_id,
    NatTrans.id_app, Functor.map_id]
  erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.id_comp]
  rfl

/-- On a complex, the derived square agrees with the termwise square via
the right derived units and the comparison maps of the exact functors. -/
@[reassoc]
lemma NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_Q_obj_fac
    (K : CochainComplex C ℤ) :
    T.mapDerivedCategory.map (F.rightDerivedFunctorUnit.app K) ≫
        (NatIso.rightDerivedFunctorCompMapDerivedCategoryIso e hS).hom.app (Q.obj K) ≫
        G.rightDerivedFunctor.map (S.mapDerivedCategoryFactors.hom.app K) =
      T.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        Q.map ((NatTrans.mapHomologicalComplex e.hom _).app K) ≫
        G.rightDerivedFunctorUnit.app ((S.mapHomologicalComplex (.up ℤ)).obj K) := by
  let d := NatIso.rightDerivedFunctorCompMapDerivedCategoryIso e hS
  have hn := d.hom.naturality ((quotientCompQhIso C).hom.app K)
  simp only [Functor.comp_map] at hn
  rw [Functor.rightDerivedFunctorUnit_app, Functor.rightDerivedFunctorUnit_app,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% hn]
  erw [NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_quotient_fac_assoc
    e hS K]
  have hs : S.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.quotient _ _).obj K) ≫
      S.mapDerivedCategory.map ((quotientCompQhIso C).hom.app K) ≫
        S.mapDerivedCategoryFactors.hom.app K =
      (quotientCompQhIso E).hom.app ((S.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [← cancel_epi (S.mapDerivedCategoryFactorsh.hom.app _), Iso.hom_inv_id_app_assoc]
    simp [Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapHomotopyCategoryFactors_inv_app]
  erw [← G.rightDerivedFunctor.map_comp, ← G.rightDerivedFunctor.map_comp, hs]
  simp only [Functor.mapHomologicalComplexCompQIso_hom_app,
    Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapHomotopyCategoryFactors_inv_app,
    Category.assoc]
  erw [Qh.map_id, Qh.map_id, Qh.map_id, Category.comp_id, Category.id_comp, Category.id_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    quotientCompQhIso_inv_naturality_assoc]

variable {S' : C ⥤ E} [S'.Additive] [PreservesFiniteLimits S'] [PreservesFiniteColimits S']
    {T' : D ⥤ B} [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
    (e' : F ⋙ T' ≅ S' ⋙ G)
    (hS' : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((S'.mapHomologicalComplex (.up ℤ)).obj I))

/-- A morphism between commuting squares still commutes after deriving the
vertical functors. The exact horizontal functors may vary on both sides. -/
lemma NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_naturality
    (σ : S ⟶ S') (τ : T ⟶ T')
    (h : ∀ X, τ.app (F.obj X) ≫ e'.hom.app X = e.hom.app X ≫ G.map (σ.app X)) :
    whiskerLeft F.rightDerivedFunctor (NatTrans.mapDerivedCategory τ) ≫
      (NatIso.rightDerivedFunctorCompMapDerivedCategoryIso e' hS').hom =
    (NatIso.rightDerivedFunctorCompMapDerivedCategoryIso e hS).hom ≫
      whiskerRight (NatTrans.mapDerivedCategory σ) G.rightDerivedFunctor := by
  apply Functor.rightDerived_ext _
    (whiskerRight F.rightDerivedFunctorUnith T.mapDerivedCategory ≫
      (associator _ _ _).hom) (HomotopyCategory.quasiIso C (.up ℤ))
  ext K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    Category.comp_id, Functor.comp_obj]
  rw [(NatTrans.mapDerivedCategory τ).naturality_assoc,
    NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_quotient_fac,
    NatIso.rightDerivedFunctorCompMapDerivedCategoryIso_hom_app_quotient_fac_assoc]
  erw [NatTrans.mapDerivedCategory_app_Qh_obj_fac_assoc τ
    ((HomotopyCategory.quotient _ _).obj ((F.mapHomologicalComplex _).obj K))]
  have hs := NatTrans.mapDerivedCategory_app_Qh_obj_fac σ ((HomotopyCategory.quotient _ _).obj K)
  have hi := (CommSq.vert_inv (g := S.mapDerivedCategoryFactorsh.app _)
    (h := S'.mapDerivedCategoryFactorsh.app _) ⟨hs⟩).w.symm
  simp only [Iso.app_inv] at hi
  rw [← Functor.map_comp, hi, Functor.map_comp]
  erw [← G.rightDerivedFunctorUnith.naturality_assoc ((HomotopyCategory.quotient _ _).map
    ((NatTrans.mapHomologicalComplex σ _).app K))]
  simp only [Functor.comp_map, Functor.mapHomotopyCategory_map]
  simp only [NatTrans.mapHomotopyCategory_app]
  erw [← Qh.map_comp_assoc, ← Qh.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 4
  ext n
  exact h (K.X n)

end CategoryTheory
