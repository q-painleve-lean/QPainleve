/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Acyclic objects and the canonical comparison to a derived functor -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w u' v' w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
    [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] (M : C)

/-- On a single object the total right derived functor vanishes exactly
when all classical right derived functors, including the zeroth, vanish. -/
theorem isZero_rightDerivedFunctor_singleFunctor_obj_iff :
    IsZero (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M)) ↔
      ∀ n : ℕ, IsZero ((F.rightDerived n).obj M) := by
  rw [isZero_iff_forall_isZero_homologyFunctor_obj]
  refine ⟨fun h n ↦ ((F.rightDerivedFunctorHomologyIso n).app M).isZero_iff.mp (h n), ?_⟩
  intro h i
  have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj M
  obtain hi | hi := lt_or_ge i 0
  · exact isZero_of_isGE _ 0 i hi
  lift i to ℕ using hi
  exact ((F.rightDerivedFunctorHomologyIso i).app M).isZero_iff.mpr (h i)

/-- A map of objects becomes invertible under the total right derived
functor if and only if every classical right derived functor inverts it. -/
theorem isIso_rightDerivedFunctor_map_singleFunctor_map_iff {M N : C} (φ : M ⟶ N) :
    IsIso (F.rightDerivedFunctor.map ((singleFunctor C 0).map φ)) ↔
      ∀ n : ℕ, IsIso ((F.rightDerived n).map φ) := by
  rw [DerivedCategory.isIso_iff]
  refine ⟨fun h n ↦ (NatIso.isIso_map_iff (F.rightDerivedFunctorHomologyIso n) φ).mp (h n), ?_⟩
  intro h i
  obtain hi | hi := lt_or_ge i 0
  · have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj M
    have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj N
    exact (isZero_of_isGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M)) 0 i hi).isIso
      (isZero_of_isGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N)) 0 i hi) _
  lift i to ℕ using hi
  exact (NatIso.isIso_map_iff (F.rightDerivedFunctorHomologyIso i) φ).mpr (h i)

/-- The comparison from the ordinary to the total right derived functor is
invertible exactly when the zeroth comparison is invertible and the
positive derived functors vanish at the object. -/
theorem isIso_rightDerivedFunctorSingleUnit_app_iff :
    IsIso ((F.rightDerivedFunctorSingleUnit 0).app M) ↔
      IsIso (F.toRightDerivedZero.app M) ∧ ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M) := by
  rw [DerivedCategory.isIso_iff]
  constructor
  · intro h
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [F.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit,
        isIso_comp_left_iff, isIso_comp_right_iff]
      exact h 0
    refine ((F.rightDerivedFunctorHomologyIso (n + 1)).app M).isZero_iff.mp ?_
    exact (isZero_homologyFunctor_obj_singleFunctor_obj (F.obj M)
      (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)).of_iso (asIso
        ((homologyFunctor D (↑(n + 1 : ℕ))).map ((F.rightDerivedFunctorSingleUnit 0).app M))).symm
  rintro ⟨h₀, h⟩ i
  obtain hi | rfl | hi := lt_trichotomy i 0
  · have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj M
    exact (isZero_homologyFunctor_obj_singleFunctor_obj (F.obj M) hi.ne).isIso
      (isZero_of_isGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M)) 0 i hi) _
  · rwa [F.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit,
      isIso_comp_left_iff, isIso_comp_right_iff] at h₀
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    cases n with
    | zero => simp at hi
    | succ n =>
      exact (isZero_homologyFunctor_obj_singleFunctor_obj (F.obj M) hi.ne').isIso
        (((F.rightDerivedFunctorHomologyIso (n + 1)).app M).isZero_iff.mpr (h n)) _

/-- The canonical derived comparison on an acyclic object. -/
noncomputable def rightDerivedFunctorSingleIso [IsIso (F.toRightDerivedZero.app M)]
    (h : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M)) :
    (singleFunctor D 0).obj (F.obj M) ≅ F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M) :=
  have := (F.isIso_rightDerivedFunctorSingleUnit_app_iff M).mpr ⟨inferInstance, h⟩
  asIso ((F.rightDerivedFunctorSingleUnit 0).app M)

@[simp] theorem rightDerivedFunctorSingleIso_hom [IsIso (F.toRightDerivedZero.app M)]
    (h : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M)) :
    (F.rightDerivedFunctorSingleIso M h).hom = (F.rightDerivedFunctorSingleUnit 0).app M := by rfl

end CategoryTheory.Functor
