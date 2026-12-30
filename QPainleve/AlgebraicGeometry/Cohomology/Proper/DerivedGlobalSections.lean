/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Semisimple
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated

/-! # Perfectness of derived global sections over a field -/

public section

universe w w' u

open CategoryTheory Limits DerivedCategory TauCeti.DerivedDeRham
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- On a proper scheme over a field the derived global sections of a finitely presented
sheaf in degree zero form a perfect complex. -/
theorem isPerfect_derivedGlobalSections_singleFunctor_zero (M : X.Modules)
    [M.IsFinitePresentation] :
    IsPerfect k ((derivedGlobalSections k X).obj ((singleFunctor X.Modules 0).obj M)) := by
  let K := (derivedGlobalSections k X).obj ((singleFunctor X.Modules 0).obj M)
  let e (i : ℕ) : (homologyFunctor (ModuleCat.{u} k) i).obj K ≅
      ModuleCat.of k (Cohomology M i) := (derivedGlobalSectionsHomologyIso k X i).app M
  refine (isPerfect_iff_of_isSemisimpleRing K).mpr ⟨?_, ?_⟩
  · rintro (i | i)
    · have := finite_cohomology_of_isProper k M i
      exact Module.Finite.equiv (e i).symm.toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (isZero_of_isGE K 0 _ (Int.negSucc_lt_zero i))
      infer_instance
  · obtain ⟨N, hN⟩ := Scheme.Hom.exists_subsingleton_cohomology_of_isAffine (X ↘ Spec (.of k))
    refine (Set.finite_Ico (0 : ℤ) N).subset fun i hi ↦ ?_
    have hi₀ : 0 ≤ i := le_of_not_gt fun h ↦ hi (isZero_of_isGE K 0 i h)
    lift i to ℕ using hi₀
    refine ⟨Int.natCast_nonneg i, lt_of_not_ge fun h ↦ hi (IsZero.of_iso ?_ (e i))⟩
    exact ModuleCat.isZero_iff_subsingleton.mpr (hN M i (by exact_mod_cast h))

open TauCeti.AlgebraicGeometry.Coherent

/-- Derived global sections over a field send bounded coherent complexes on a proper scheme
to perfect complexes. -/
theorem isPerfect_derivedGlobalSections_of_DCohBounded {K : DerivedCategory X.Modules}
    (hK : DCohBounded X K) : IsPerfect k ((derivedGlobalSections k X).obj K) := by
  let P := ObjectProperty.inverseImage (IsPerfect k) (derivedGlobalSections k X)
  obtain ⟨hcoh, hb⟩ := DCohBounded.mem_iff.mp hK
  refine P.prop_of_bounded_of_homology (X := K) hb fun i ↦ ?_
  let M := (homologyFunctor X.Modules i).obj K
  have : M.IsFinitePresentation := DCoh.mem_iff.mp hcoh i
  exact P.prop_of_iso (((singleFunctors X.Modules).shiftIso (-i) i 0 (neg_add_cancel i)).app M)
    (P.le_shift (-i) ((singleFunctor X.Modules 0).obj M)
      (isPerfect_derivedGlobalSections_singleFunctor_zero k M))

open TauCeti.AlgebraicGeometry

/-- Derived global sections preserve perfection on a proper scheme over a field. -/
theorem isPerfect_derivedGlobalSections_of_isPerfect {K : DerivedCategory X.Modules}
    (hK : isPerfect X K) :
    IsPerfect k ((derivedGlobalSections k X).obj K) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  exact isPerfect_derivedGlobalSections_of_DCohBounded k
    (DCohBounded.of_isPerfect_of_isCompact_cohomologySupport hK
      (TopologicalSpace.NoetherianSpace.isCompact _))

end AlgebraicGeometry.Scheme.Modules
