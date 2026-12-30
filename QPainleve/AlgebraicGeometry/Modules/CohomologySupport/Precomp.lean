/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Restriction
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-! # Precomposition away from the support of a cone -/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory ObjectProperty

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K : DerivedCategory X.Modules} {M N : X.Modules}

/-- Precomposition is bijective if the cone support misses the closed target support. -/
theorem bijective_precomp_of_disjoint_cohomologySupport
    {T : Triangle (DerivedCategory X.Modules)} (hT : T ∈ distTriang _)
    (h : Disjoint (cohomologySupport T.obj₃) (closure (cohomologySupport K))) (n : ℤ) :
    Function.Bijective (fun g : T.obj₂ ⟶ K⟦n⟧ ↦ T.mor₁ ≫ g) := by
  refine (leftOrthogonal_obj₁_iff_bijective_precomp (inv_rot_of_distTriang T hT) K).mp
    (leftOrthogonal_of_subsingleton fun d ↦ ?_) n
  apply subsingleton_hom_of_disjoint_cohomologySupport_closure
  change Disjoint (cohomologySupport (T.obj₃⟦(-1 : ℤ)⟧)) _
  simpa only [cohomologySupport_shift] using h

/-- A monomorphism whose cokernel support misses the closed target support induces an
isomorphism on graded Hom into the target. -/
theorem bijective_precomp_singleFunctor_map_of_disjoint_cokernel
    (f : M ⟶ N) [Mono f]
    (h : Disjoint (cokernel f).stalkSupport (closure (cohomologySupport K))) (n : ℤ) :
    Function.Bijective (fun g : (singleFunctor X.Modules 0).obj N ⟶ K⟦n⟧ ↦
      (singleFunctor X.Modules 0).map f ≫ g) := by
  have hs : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  refine bijective_precomp_of_disjoint_cohomologySupport hs.singleTriangle_distinguished ?_ n
  change Disjoint (cohomologySupport ((singleFunctor X.Modules 0).obj (cokernel f))) _
  rwa [cohomologySupport_singleFunctor]

/-- An isomorphism near the closed support of the target induces a bijection on
graded maps into it, with no restriction on the source complexes. -/
theorem bijective_precomp_of_isIso_derivedRestrict_map
    {A B : DerivedCategory X.Modules} (f : A ⟶ B) (U : X.Opens)
    [HasDerivedCategory.{v} U.toScheme.Modules] (hf : IsIso (U.ι.derivedRestrict.map f))
    (h : closure (cohomologySupport K) ⊆ U) (n : ℤ) :
    Function.Bijective (fun g : B ⟶ K⟦n⟧ ↦ f ≫ g) := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine bijective_precomp_of_disjoint_cohomologySupport hT ?_ n
  have hz : IsZero (U.ι.derivedRestrict.obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (U.ι.derivedRestrict.map_distinguished _ hT)).mpr hf
  rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, U.range_ι] at hz
  exact hz.symm.mono_right h

/-- It suffices that a map be invertible on a neighborhood of the target support. -/
theorem bijective_precomp_singleFunctor_map_of_isIso_restrict
    (f : M ⟶ N) (U : X.Opens) (hf : IsIso ((restrictFunctor U.ι).map f))
    (h : closure (cohomologySupport K) ⊆ U) (n : ℤ) :
    Function.Bijective (fun g : (singleFunctor X.Modules 0).obj N ⟶ K⟦n⟧ ↦
      (singleFunctor X.Modules 0).map f ≫ g) := by
  let := HasDerivedCategory.standard U.toScheme.Modules
  refine bijective_precomp_of_isIso_derivedRestrict_map _ U ?_ h n
  apply (NatIso.isIso_map_iff ((restrictFunctor U.ι).mapDerivedCategorySingleFunctor 0) f).mpr
  simp only [Functor.comp_map]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
