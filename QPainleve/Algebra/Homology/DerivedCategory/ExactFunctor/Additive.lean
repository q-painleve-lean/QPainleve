/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-! # Additivity of the action of exact functors on derived categories -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe v w

namespace CategoryTheory

open NatTrans

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The transformation induced on derived categories is additive in the input map. -/
def Functor.mapDerivedCategoryAddMonoidHom (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⟶ G) →+ (F.mapDerivedCategory ⟶ G.mapDerivedCategory) :=
  AddMonoidHom.mk' NatTrans.mapDerivedCategory fun f g ↦ by
    apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso C (.up ℤ))
    intro K
    have e : ((f + g).mapHomologicalComplex (.up ℤ)).app K =
        (f.mapHomologicalComplex (.up ℤ)).app K + (g.mapHomologicalComplex (.up ℤ)).app K := by
      apply HomologicalComplex.hom_ext
      intro i
      rfl
    simp only [app_add, mapDerivedCategory_app_Q_obj, e, Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

@[simp] theorem Functor.mapDerivedCategoryAddMonoidHom_apply (f : F ⟶ G) :
    F.mapDerivedCategoryAddMonoidHom G f = f.mapDerivedCategory := (rfl)

namespace NatTrans

@[simp] theorem mapDerivedCategory_zero :
    mapDerivedCategory (0 : F ⟶ G) = 0 :=
  (F.mapDerivedCategoryAddMonoidHom G).map_zero

@[simp] theorem mapDerivedCategory_add (f g : F ⟶ G) :
    (f + g).mapDerivedCategory = f.mapDerivedCategory + g.mapDerivedCategory :=
  (F.mapDerivedCategoryAddMonoidHom G).map_add f g

@[simp] theorem mapDerivedCategory_sub (f g : F ⟶ G) :
    (f - g).mapDerivedCategory = f.mapDerivedCategory - g.mapDerivedCategory :=
  map_sub (F.mapDerivedCategoryAddMonoidHom G) f g

@[simp] theorem mapDerivedCategory_sum {ι : Type*} (s : Finset ι) (f : ι → (F ⟶ G)) :
    mapDerivedCategory (∑ i ∈ s, f i) = ∑ i ∈ s, (f i).mapDerivedCategory :=
  map_sum (F.mapDerivedCategoryAddMonoidHom G) f s

end NatTrans

end CategoryTheory
