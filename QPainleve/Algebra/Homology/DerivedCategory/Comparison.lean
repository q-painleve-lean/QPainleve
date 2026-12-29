/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.HeartDetection
public import QPainleve.CategoryTheory.Triangulated.TStructure.IsoLocus
public import QPainleve.CategoryTheory.Triangulated.TStructure.VertexRestriction
public import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In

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

open CategoryTheory Limits ZeroObject Triangulated DerivedCategory DerivedCategory.TStructure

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

instance [∀ i, HasZeroMorphisms (D i)]
    [∀ i, (F i).PreservesZeroMorphisms] [∀ i, (G i).PreservesZeroMorphisms] :
    (commonIsoLocus τ).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (commonIsoLocus_iff _ _).mpr fun i ↦
    ((F i).map_isZero (isZero_zero _)).isIso ((G i).map_isZero (isZero_zero _)) _⟩

variable [∀ i, Abelian (D i)]
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)] [∀ i, (G i).Additive]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

/-- The conditions on cohomology are exactly invertibility of the derived
comparisons. Each target may have its own abelian category. -/
theorem homologyIn_commonIsoLocus_eq [∀ i, HasDerivedCategory.{w'} (D i)] :
    homologyIn.{w} (commonIsoLocus τ) = ⨅ i, (τ i).mapDerivedCategory.isoLocus := by
  ext K
  simp only [homologyIn_iff, commonIsoLocus_iff, iInf_apply, iInf_Prop_eq, isoLocus_iff,
    isIso_mapDerivedCategory_app_iff]
  exact forall_comm

instance : (homologyIn.{w} (commonIsoLocus τ)).IsTriangulated := by
  let := fun i ↦ HasDerivedCategory.standard (D i)
  rw [homologyIn_commonIsoLocus_eq τ]
  infer_instance

/-- The ordinary comparison subcategory is a heart of the induced t-structure. -/
noncomputable instance :
    ((homologyIn.{w} (commonIsoLocus τ)).tStructure t).Heart (commonIsoLocus τ).FullSubcategory :=
  (homologyIn (commonIsoLocus τ)).tStructureHeart t _ fun A ↦
    homologyIn_singleFunctor_obj_iff A 0

end Derived

variable [Abelian C] [∀ i, Abelian (D i)]
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)] [∀ i, (G i).Additive]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

noncomputable instance : Abelian (commonIsoLocus τ).FullSubcategory := by
  let := HasDerivedCategory.standard C
  exact ((homologyIn (commonIsoLocus τ)).tStructure t).heartAbelian _

/-- The inclusion into the ambient category is exact. -/
theorem exact_commonIsoLocus_ι :
    PreservesFiniteLimits (commonIsoLocus τ).ι ∧ PreservesFiniteColimits (commonIsoLocus τ).ι := by
  let := HasDerivedCategory.standard C
  exact (homologyIn (commonIsoLocus τ)).exact_ι_of_tStructureHeart t _
    fun A ↦ homologyIn_singleFunctor_obj_iff A 0

instance : PreservesFiniteLimits (commonIsoLocus τ).ι := (exact_commonIsoLocus_ι τ).1

instance : PreservesFiniteColimits (commonIsoLocus τ).ι := (exact_commonIsoLocus_ι τ).2

end CategoryTheory.NatTrans
