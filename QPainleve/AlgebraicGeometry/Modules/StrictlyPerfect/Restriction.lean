/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Restriction
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Support
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Support

/-! # Testing the determinant comparison in codimension one -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

universe w v

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules] {K : CochainComplex X.Modules ℤ}

/-- A comparison on any open containing the codimension-one points is equivalent
to the global comparison. The restriction on the right is termwise, so no separate
choice of a strictly perfect representative on the open is needed. -/
theorem derivedTorsionClass_eq_determinantClass_iff_pullback
    (h : isStrictlyPerfect X K) {U : Scheme.{u}} [Nonempty U]
    [HasDerivedCategory.{v} U.Modules] (j : U ⟶ X) [IsOpenImmersion j]
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    letI : IsIntegral U := isIntegral_of_isOpenImmersion j
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    letI := j.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
    derivedTorsionClass (Q.obj K) = Additive.ofMul h.determinantClass ↔
      derivedTorsionClass (Q.obj (((pullback j).mapHomologicalComplex (.up ℤ)).obj K)) =
        Additive.ofMul (h.map_pullback j).determinantClass := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsNoetherian U := isNoetherian_of_finiteType j
  have := j.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
  have hk : homologyIn (isFinitePresentation X) (Q.obj K) :=
    homologyIn_Q_obj fun i ↦ (((isStrictlyPerfect_iff K).mp h).2 i).2
  have e : (pullback j).mapDerivedCategory.obj (Q.obj K) ≅
      Q.obj (((pullback j).mapHomologicalComplex (.up ℤ)).obj K) :=
    (pullback j).mapDerivedCategoryFactors.app K
  rw [← derivedTorsionClass_eq_of_iso e,
    derivedTorsionClass_mapDerivedCategory_pullback j hk (Or.inr hj),
    h.determinantClass_map_pullback, Additive.ofMul.injective.eq_iff,
    (LineBundleClass.pullback_bijective_of_forall_mem_range j hj).1.eq_iff]
  exact Additive.toMul.injective.eq_iff.symm

/-- The comparison holds without any local projective dimension hypothesis when
the support misses codimension one. This includes complexes with point support
on an integral surface. -/
theorem derivedTorsionClass_eq_determinantClass_of_forall_notMem_cohomologySupport
    (h : isStrictlyPerfect X K)
    (hs : ∀ p : CodimensionOnePoint X, (p : X) ∉ cohomologySupport (Q.obj K)) :
    derivedTorsionClass (Q.obj K) = Additive.ofMul h.determinantClass := by
  rw [derivedTorsionClass_def, derivedTorsionDivisor_eq_zero_of_forall_notMem_cohomologySupport hs,
    map_zero, h.determinantClass_eq_one_of_forall_notMem_cohomologySupport hs, ofMul_one]

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
