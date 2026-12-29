/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SingleDegree
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Right derived functors on acyclic objects placed in an arbitrary degree -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w u' v' w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] (n : ℤ)

/-- Acyclicity alone bounds the derived image of a single object from above. -/
theorem isLE_rightDerivedFunctor_single_of_acyclic (M : C)
    (h : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M)) :
    (F.rightDerivedFunctor.obj ((singleFunctor C n).obj M)).IsLE n := by
  refine (isLE_iff _ n).mpr fun j hj ↦ ?_
  exact (h ((j - n).toNat - 1)).of_iso
    ((F.rightDerivedFunctorSingleHomologyIso n _ j (by omega)).app M)

section

variable (M : C)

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
def rightDerivedFunctorSingleIso [IsIso (F.toRightDerivedZero.app M)]
    (h : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M)) :
    (singleFunctor D 0).obj (F.obj M) ≅ F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M) :=
  have := (F.isIso_rightDerivedFunctorSingleUnit_app_iff M).mpr ⟨inferInstance, h⟩
  asIso ((F.rightDerivedFunctorSingleUnit 0).app M)

@[simp] theorem rightDerivedFunctorSingleIso_hom [IsIso (F.toRightDerivedZero.app M)]
    (h : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M)) :
    (F.rightDerivedFunctorSingleIso M h).hom = (F.rightDerivedFunctorSingleUnit 0).app M := by rfl

end

variable [PreservesFiniteLimits F]

/-- On an acyclic object in degree `n`, the total right derived functor of
a left exact functor is the ordinary functor in the same degree. -/
def rightDerivedFunctorSingleIsoOfAcyclic (M : C)
    (h : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M)) :
    F.rightDerivedFunctor.obj ((singleFunctor C n).obj M) ≅
      (singleFunctor D n).obj (F.obj M) := by
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n M h
  exact isoSingleFunctorHomology _ n ≪≫
    (singleFunctor D n).mapIso ((F.rightDerivedFunctorSingleSelfIso n).app M)

/-- The comparison induces the usual identification in the original degree. -/
@[reassoc (attr := simp)]
theorem homologyFunctor_map_rightDerivedFunctorSingleIsoOfAcyclic_hom (M : C)
    (h : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M)) :
    (homologyFunctor D n).map (F.rightDerivedFunctorSingleIsoOfAcyclic n M h).hom ≫
      (singleFunctorCompHomologyFunctorIso D n).hom.app (F.obj M) =
        (F.rightDerivedFunctorSingleSelfIso n).hom.app M := by
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n M h
  exact homologyFunctor_map_isoSingleFunctorHomology_hom_comp
    (Y := F.rightDerivedFunctor.obj ((singleFunctor C n).obj M)) (q := n)
    ((F.rightDerivedFunctorSingleSelfIso n).hom.app M)

/-- Naturality of the comparison between acyclic objects. -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorSingleIsoOfAcyclic_hom_naturality {M N : C}
    (hM : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M))
    (hN : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj N)) (f : M ⟶ N) :
    F.rightDerivedFunctor.map ((singleFunctor C n).map f) ≫
        (F.rightDerivedFunctorSingleIsoOfAcyclic n N hN).hom =
      (F.rightDerivedFunctorSingleIsoOfAcyclic n M hM).hom ≫
        (singleFunctor D n).map (F.map f) := by
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n M hM
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n N hN
  exact ((CommSq.mk (isoSingleFunctorHomology_hom_naturality (q := n)
    (F.rightDerivedFunctor.map ((singleFunctor C n).map f)))).vert_comp
      ((singleFunctor D n).map_commSq
        (CommSq.mk ((F.rightDerivedFunctorSingleSelfIso n).hom.naturality f)))).w

/-- In degree zero the inverse comparison for a left exact functor
is the canonical derived unit. -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorSingleIsoOfAcyclic_zero_inv (M : C)
    (h : ∀ i : ℕ, IsZero ((F.rightDerived (i + 1)).obj M)) :
    (F.rightDerivedFunctorSingleIsoOfAcyclic 0 M h).inv =
      (F.rightDerivedFunctorSingleUnit 0).app M := by
  apply (cancel_mono (F.rightDerivedFunctorSingleIsoOfAcyclic 0 M h).hom).mp
  rw [Iso.inv_hom_id]
  apply hom_ext_of_isLE
  rw [Functor.map_comp, Functor.map_id,
    ← cancel_mono ((singleFunctorCompHomologyFunctorIso D 0).hom.app (F.obj M)),
    Category.id_comp, Category.assoc,
    homologyFunctor_map_rightDerivedFunctorSingleIsoOfAcyclic_hom,
    rightDerivedFunctorSingleSelfIso_zero_hom_app, ← Category.assoc,
    ← IsIso.comp_inv_eq, IsIso.inv_inv,
    F.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit,
    Iso.hom_inv_id_app_assoc]

end CategoryTheory.Functor
