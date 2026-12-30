/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.WeilDivisor.OpenImmersion
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Restriction
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.EulerSum.Map
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Basic

/-! # Restriction of signed cohomology cycles -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace DerivedCategory

universe w v

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{v} U.Modules]
    {K : DerivedCategory X.Modules}

section Cycle

variable [IrreducibleSpace X] [IrreducibleSpace U] [IsNoetherian X]

/-- Restricting coherent cohomology commutes with the signed cycle for bounded
complexes. The same holds for unbounded cohomology if the open contains all
codimension-one points, since restriction then preserves nonzero cycles. -/
theorem derivedTorsionDivisor_mapDerivedCategory_pullback
    (hk : homologyIn (isFinitePresentation X) K)
    (hs : TStructure.t.bounded K ∨ ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    derivedTorsionDivisor ((pullback j).mapDerivedCategory.obj K) =
      WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)
        (derivedTorsionDivisor K) := by
  have : IsNoetherian U := isNoetherian_of_finiteType j
  rw [derivedTorsionDivisor_def, derivedTorsionDivisor_def]
  refine homologyEulerSum_mapDerivedCategory_obj _ _ (fun e ↦ torsionDivisorOrZero_eq_of_iso e)
    (fun i ↦ ?_) (hs.imp
      (hasFiniteSupport_homologyEulerSum torsionDivisorOrZero_eq_zero_of_isZero)
      (fun hj ↦ (WeilDivisor.pullback_bijective_of_forall_mem_range j hj).1))
  have : ((homologyFunctor X.Modules i).obj K).IsFinitePresentation :=
    (homologyIn_iff _).mp hk i
  exact torsionDivisorOrZero_pullback j _

/-- Equality of signed cycles can be tested after deleting a closed set of
codimension at least two, even for unbounded complexes. -/
theorem derivedTorsionDivisor_eq_iff_mapDerivedCategory_pullback
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j)
    {L : DerivedCategory X.Modules} (hk : homologyIn (isFinitePresentation X) K)
    (hl : homologyIn (isFinitePresentation X) L) :
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    derivedTorsionDivisor K = derivedTorsionDivisor L ↔
      derivedTorsionDivisor ((pullback j).mapDerivedCategory.obj K) =
        derivedTorsionDivisor ((pullback j).mapDerivedCategory.obj L) := by
  have : IsNoetherian U := isNoetherian_of_finiteType j
  rw [derivedTorsionDivisor_mapDerivedCategory_pullback j hk (Or.inr hj),
    derivedTorsionDivisor_mapDerivedCategory_pullback j hl (Or.inr hj),
    (WeilDivisor.pullback_bijective_of_forall_mem_range j hj).1.eq_iff]

end Cycle

variable [IsIntegral X] [IsNoetherian X] [Nonempty U]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The Picard class of the signed cycle commutes with restriction. -/
theorem derivedTorsionClass_mapDerivedCategory_pullback
    (hk : homologyIn (isFinitePresentation X) K)
    (hs : TStructure.t.bounded K ∨ ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    letI : IsIntegral U := isIntegral_of_isOpenImmersion j
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    letI := j.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
    derivedTorsionClass ((pullback j).mapDerivedCategory.obj K) =
      Additive.ofMul (LineBundleClass.pullback j (derivedTorsionClass K).toMul) := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsNoetherian U := isNoetherian_of_finiteType j
  have := j.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
  rw [derivedTorsionClass_def, derivedTorsionClass_def,
    derivedTorsionDivisor_mapDerivedCategory_pullback j hk hs,
    LineBundleClass.pullback_weilToLineBundleClassHom]

end DerivedCategory
