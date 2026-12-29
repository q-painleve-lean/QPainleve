/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.HeartDetection
public import QPainleve.CategoryTheory.Triangulated.TStructure.IsoLocus
public import QPainleve.CategoryTheory.Triangulated.TStructure.VertexRestriction
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Heart

/-!
# A derived category with comparison maps required to be invertible

Fix a family of natural transformations between exact functors out of an
abelian category. The objects satisfying all comparison conditions form an
abelian category with exact inclusion. We realize it as the heart of the
full subcategory of derived objects satisfying the conditions in every
cohomological degree. This describes, for example, diagrams with specified
arrows invertible after exact localization.

The construction takes place inside the ambient derived category. It does
not require a derived equivalence with the derived category of the heart.
-/

public section

open CategoryTheory Limits Triangulated DerivedCategory DerivedCategory.TStructure

universe w w'

namespace CategoryTheory.NatTrans

variable {C I : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)]
  {F G : ∀ i, C ⥤ D i} (τ : ∀ i, F i ⟶ G i)

/-- The objects where every comparison map is an isomorphism. -/
def commonIsoLocus : ObjectProperty C := ⨅ i, (τ i).isoLocus

/-- Test the comparison conditions one at a time. -/
theorem commonIsoLocus_iff (X : C) :
    commonIsoLocus τ X ↔ ∀ i, IsIso ((τ i).app X) := by
  simp [commonIsoLocus]

instance : (commonIsoLocus τ).IsStableUnderRetracts := by
  unfold commonIsoLocus
  infer_instance

section Derived

variable [Abelian C] [HasDerivedCategory.{w} C]

/-- Impose the comparison conditions on all cohomology objects. -/
def derivedIsoLocus : ObjectProperty (DerivedCategory C) :=
  fun K ↦ ∀ n : ℤ, commonIsoLocus τ ((homologyFunctor C n).obj K)

/-- The defining condition for the derived comparison subcategory. -/
theorem derivedIsoLocus_iff (K : DerivedCategory C) :
    derivedIsoLocus τ K ↔ ∀ n : ℤ, commonIsoLocus τ ((homologyFunctor C n).obj K) :=
  Iff.rfl

instance : (derivedIsoLocus.{w} τ).IsClosedUnderIsomorphisms where
  of_iso e h := (derivedIsoLocus_iff _ _).mpr fun n ↦
    (commonIsoLocus τ).prop_of_iso ((homologyFunctor C n).mapIso e)
      ((derivedIsoLocus_iff _ _).mp h n)

/-- On single objects, the derived condition reduces to the original one. -/
@[simp]
theorem derivedIsoLocus_singleFunctor [∀ i, HasZeroMorphisms (D i)]
    [∀ i, (F i).PreservesZeroMorphisms] [∀ i, (G i).PreservesZeroMorphisms]
    (A : C) (n : ℤ) :
    derivedIsoLocus τ ((singleFunctor C n).obj A) ↔ commonIsoLocus τ A := by
  rw [derivedIsoLocus_iff]
  have e := (singleFunctorCompHomologyFunctorIso C n).app A
  refine ⟨fun h ↦ (commonIsoLocus τ).prop_of_iso e (h n), fun h m ↦ ?_⟩
  by_cases hm : m = n
  · subst m
    exact (commonIsoLocus τ).prop_of_iso e.symm h
  · have hz := isZero_homologyFunctor_obj_singleFunctor_obj A hm (n := n)
    exact (commonIsoLocus_iff _ _).mpr fun i ↦
      ((F i).map_isZero hz).isIso ((G i).map_isZero hz) _

variable [∀ i, Abelian (D i)]
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)] [∀ i, (G i).Additive]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

/-- The conditions on cohomology are exactly invertibility of the derived
comparisons. Each target may have its own abelian category. -/
theorem derivedIsoLocus_eq [∀ i, HasDerivedCategory.{w'} (D i)] :
    derivedIsoLocus.{w} τ = ⨅ i, (τ i).mapDerivedCategory.isoLocus := by
  ext K
  simp only [derivedIsoLocus_iff, commonIsoLocus_iff, iInf_apply, iInf_Prop_eq, isoLocus_iff,
    isIso_mapDerivedCategory_app_iff]
  exact forall_comm

instance : (derivedIsoLocus.{w} τ).IsTriangulated := by
  let := fun i ↦ HasDerivedCategory.standard (D i)
  rw [derivedIsoLocus_eq τ]
  infer_instance

instance : (derivedIsoLocus.{w} τ).HasInducedTStructure t := by
  let := fun i ↦ HasDerivedCategory.standard (D i)
  have := fun i ↦ (τ i).mapDerivedCategory.hasInducedTStructure_isoLocus t t
  suffices ∀ (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated],
      P = ⨅ i, (τ i).mapDerivedCategory.isoLocus → P.HasInducedTStructure t from
    this _ (derivedIsoLocus_eq τ)
  rintro _ _ rfl
  infer_instance

/-- The ordinary comparison subcategory is a heart of the induced t-structure. -/
noncomputable instance :
    ((derivedIsoLocus.{w} τ).tStructure t).Heart (commonIsoLocus τ).FullSubcategory :=
  (derivedIsoLocus τ).tStructureHeart t _ fun A ↦ derivedIsoLocus_singleFunctor τ A 0

/-- The embedding of this heart into the ambient derived category places the
underlying objects in degree zero, also on morphisms. -/
theorem ιHeart_derivedIsoLocus_comp_ι :
    ((derivedIsoLocus.{w} τ).tStructure t).ιHeart (H := (commonIsoLocus τ).FullSubcategory) ⋙
      (derivedIsoLocus τ).ι = (commonIsoLocus τ).ι ⋙ singleFunctor C 0 := by
  rfl

end Derived

variable [Abelian C] [∀ i, Abelian (D i)]
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)] [∀ i, (G i).Additive]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

noncomputable instance : Abelian (commonIsoLocus τ).FullSubcategory := by
  let := HasDerivedCategory.standard C
  exact ((derivedIsoLocus τ).tStructure t).heartAbelian _

/-- The inclusion into the ambient category is exact. -/
theorem exact_commonIsoLocus_ι :
    PreservesFiniteLimits (commonIsoLocus τ).ι ∧ PreservesFiniteColimits (commonIsoLocus τ).ι := by
  let := HasDerivedCategory.standard C
  exact (derivedIsoLocus τ).exact_ι_of_tStructureHeart t _
    fun A ↦ derivedIsoLocus_singleFunctor τ A 0

instance : PreservesFiniteLimits (commonIsoLocus τ).ι := (exact_commonIsoLocus_ι τ).1

instance : PreservesFiniteColimits (commonIsoLocus τ).ι := (exact_commonIsoLocus_ι τ).2

end CategoryTheory.NatTrans
