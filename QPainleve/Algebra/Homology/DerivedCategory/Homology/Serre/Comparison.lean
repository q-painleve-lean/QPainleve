/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Comparison
public import QPainleve.CategoryTheory.NatTrans.Serre
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Serre.Class

/-!
# Exact comparisons modulo Serre classes

A comparison of two exact functors is invertible modulo a Serre class if
both its kernel and its cokernel belong to the class. In the derived
category this amounts to the cone having cohomology in the class. Serre
localization realizes the condition as an ordinary isomorphism locus.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w w'

namespace CategoryTheory.NatTrans

variable {C I : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)]
  {F G : ∀ i, C ⥤ D i} (τ : ∀ i, F i ⟶ G i)
  [∀ i, Abelian (D i)] (P : ∀ i, ObjectProperty (D i)) [∀ i, (P i).IsSerreClass]

variable [Abelian C] [HasDerivedCategory.{w} C]
  [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)]
  [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts in
instance : (homologyIn.{w} (commonIsoModSerre τ P)).IsTriangulated := by
  have := fun i ↦ (F i).additive_of_preservesBinaryBiproducts
  have := fun i ↦ (G i).additive_of_preservesBinaryBiproducts
  let := fun i ↦ ObjectProperty.SerreClassLocalization.abelian (P i).isoModSerre.Q (P i)
  have := fun i ↦ ObjectProperty.SerreClassLocalization.preservesFiniteLimits
    (P i).isoModSerre.Q (P i)
  have := fun i ↦ ObjectProperty.SerreClassLocalization.preservesFiniteColimits
    (P i).isoModSerre.Q (P i)
  rw [commonIsoModSerre_eq]
  infer_instance

variable [∀ i, (F i).Additive] [∀ i, (G i).Additive]

/-- The comparison cone has cohomology in the specified Serre class if
and only if the comparison on each homology object is invertible modulo
that class. -/
theorem homologyIn_commonIsoModSerre_iff [∀ i, HasDerivedCategory.{w'} (D i)]
    (X : DerivedCategory C) :
    homologyIn (commonIsoModSerre τ P) X ↔
      ∀ i, (homologyIn (P i)).trW ((τ i).mapDerivedCategory.app X) := by
  simp only [homologyIn_iff, commonIsoModSerre_iff, trW_homologyIn_iff]
  rw [forall_comm]
  refine forall_congr' fun i ↦ forall_congr' fun n ↦ ?_
  symm
  apply (P i).isoModSerre.arrow_mk_iso_iff
  exact Arrow.isoMk (((F i).mapDerivedCategoryCompHomologyFunctorIso n).app X)
    (((G i).mapDerivedCategoryCompHomologyFunctorIso n).app X)
    (homologyFunctor_map_mapDerivedCategory_app (τ i) X n).symm

end CategoryTheory.NatTrans
