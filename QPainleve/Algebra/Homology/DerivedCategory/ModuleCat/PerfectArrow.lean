/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Serre.Class
public import QPainleve.Algebra.Category.ModuleCat.SerreClass
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Semisimple

import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty

/-!
# Arrows with perfect cofiber over a semisimple ring

Over a field, or more generally a semisimple ring, an arrow in the derived category
has perfect cofiber if and only if all its cohomology maps have finitely generated
kernel and cokernel and all but finitely many are isomorphisms. For bounded endpoints
only the first test is needed.

Both complementary truncations of the arrow preserve this property, and together
they detect it. This applies to perfect fibers as well, by
`ObjectProperty.trW_iff_of_distinguished'`.
-/

public section

open CategoryTheory Limits Pretriangulated Filter TauCeti.DerivedDeRham

namespace DerivedCategory

open TStructure

universe w v u

variable {R : Type u} [Ring R] [IsSemisimpleRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  {X Y : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y)

local notation "H" => homologyFunctor (ModuleCat R)

/-- An arrow over a semisimple ring has perfect cofiber if and only if it induces
isomorphisms modulo finitely generated modules in all degrees, and actual isomorphisms
in all but finitely many degrees. -/
theorem trW_isPerfect_iff :
    ObjectProperty.trW (IsPerfect R) f ↔
      (∀ i : ℤ, (ModuleCat.isFG R).isoModSerre ((H i).map f)) ∧
        ∀ᶠ i : ℤ in cofinite, IsIso ((H i).map f) := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (ObjectProperty.trW_iff_of_distinguished (IsPerfect R) _ hT).trans ?_
  rw [isPerfect_iff_of_isSemisimpleRing, ← eventually_cofinite]
  refine and_congr ?_ ?_
  · simpa only [ModuleCat.isFG_iff, shift_homologyFunctor, Triangle.mk_mor₁] using
      Triangle.forall_prop_homology_obj₃_iff _ (H 0) hT (ModuleCat.isFG R)
  · simpa only [ObjectProperty.isoModSerre_isZero_iff, shift_homologyFunctor,
      Triangle.mk_mor₁] using
      Triangle.eventually_prop_homology_obj₃_iff _ (H 0) hT IsZero

/-- If only one cohomology arrow may fail to be an isomorphism, its
kernel and cokernel decide perfectness of the fibre. -/
theorem trW_isPerfect_iff_of_isIso_off (d : ℤ)
    (he : ∀ i, i ≠ d → IsIso ((H i).map f)) :
    ObjectProperty.trW (IsPerfect R) f ↔ (ModuleCat.isFG R).isoModSerre ((H d).map f) := by
  rw [trW_isPerfect_iff]
  refine ⟨fun h ↦ h.1 d, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · by_cases hi : i = d
    · exact hi.symm ▸ h
    · have := he i hi
      exact MorphismProperty.of_isIso _ _
  · filter_upwards [(Set.finite_singleton d).eventually_cofinite_notMem] with i hi
    exact he i hi

/-- For bounded endpoints over a semisimple ring, perfectness of the cofiber
is equivalent to finite generation of the linear kernels and quotients by the
ranges. There is no finite generation hypothesis on the endpoints. -/
theorem trW_isPerfect_iff_of_bounded (hX : t.bounded X) (hY : t.bounded Y) :
    ObjectProperty.trW (IsPerfect R) f ↔
      ∀ i : ℤ, Module.Finite R ((H i).map f).hom.ker ∧
        Module.Finite R ((H i).obj Y ⧸ ((H i).map f).hom.range) := by
  rw [trW_isPerfect_iff]
  simp only [ModuleCat.isoModSerre_isFG_iff]
  refine and_iff_left ?_
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hY
  filter_upwards [(Set.finite_Icc (min a c) (max b d)).eventually_cofinite_notMem] with i hi
  simp only [Set.mem_Icc] at hi
  have h : IsZero ((H i).obj X) ∧ IsZero ((H i).obj Y) := by
    by_cases h : i < min a c
    · exact ⟨isZero_of_isGE X a i (by lia), isZero_of_isGE Y c i (by lia)⟩
    · exact ⟨isZero_of_isLE X b i (by lia), isZero_of_isLE Y d i (by lia)⟩
  rw [h.1.eq_of_src ((H i).map f) 0, isIsoZero_iff_source_target_isZero]
  exact h

/-- Truncating both endpoints preserves perfectness of the cofiber, and the two
complementary truncations detect it jointly even for unbounded endpoints. -/
theorem trW_isPerfect_iff_truncLT_and_truncGE (n : ℤ) :
    ObjectProperty.trW (IsPerfect R) f ↔
      ObjectProperty.trW (IsPerfect R) ((t.truncLT n).map f) ∧
      ObjectProperty.trW (IsPerfect R) ((t.truncGE n).map f) := by
  have h (i : ℤ) : IsIso ((H i).map f) ↔
      IsIso ((H i).map ((t.truncLT n).map f)) ∧ IsIso ((H i).map ((t.truncGE n).map f)) := by
    simpa only [ObjectProperty.isoModSerre_isZero_iff] using
      isoModSerre_homologyFunctor_map_iff_truncLT_and_truncGE IsZero f i n
  simp only [trW_isPerfect_iff]
  rw [and_and_and_comm, ← forall_and, ← eventually_and]
  exact and_congr (forall_congr' fun i ↦
    isoModSerre_homologyFunctor_map_iff_truncLT_and_truncGE (ModuleCat.isFG R) f i n)
    (eventually_congr (Eventually.of_forall h))

end DerivedCategory
