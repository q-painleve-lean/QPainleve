/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.NatTrans.IsoLocus
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.CategoryTheory.Triangulated.IsoLocus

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

section Derived

variable [Abelian C] [HasDerivedCategory.{w} C]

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

end Derived

end CategoryTheory.NatTrans
