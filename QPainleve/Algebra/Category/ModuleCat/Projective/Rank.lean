/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.RingTheory.PicardGroup.RankOne

/-! # Finite projective modules of a fixed rank -/

public section

open CategoryTheory TauCeti
open Module (rankAtStalk)

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The class of finite projective modules of a fixed rank. -/
def projectivesOfRank (R : Type u) [CommRing R] (r : ℕ) : ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ finiteProjectiveModules R M ∧ ∀ p : PrimeSpectrum R, rankAtStalk M p = r

theorem projectivesOfRank_iff (M : ModuleCat.{u} R) (r : ℕ) :
    projectivesOfRank R r M ↔ Module.Finite R M ∧ Module.Projective R M ∧
      ∀ p : PrimeSpectrum R, rankAtStalk M p = r := by
  rw [projectivesOfRank, finiteProjectiveModules_iff, and_assoc]

instance (r : ℕ) : (projectivesOfRank R r).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    refine ⟨(finiteProjectiveModules R).prop_of_iso e h.1, ?_⟩
    rw [← Module.rankAtStalk_eq_of_equiv e.toLinearEquiv]
    exact h.2

@[simp] theorem projectivesOfRank_one_iff (M : ModuleCat.{u} R) :
    projectivesOfRank R 1 M ↔ Module.Invertible R M := by
  rw [projectivesOfRank_iff, Module.invertible_iff_rankAtStalk_eq_one]

@[simp] theorem projectivesOfRank_zero_iff (M : ModuleCat.{u} R) :
    projectivesOfRank R 0 M ↔ CategoryTheory.Limits.IsZero M := by
  rw [projectivesOfRank_iff, isZero_iff_subsingleton]
  constructor
  · rintro ⟨_, _, h⟩
    exact (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).mp (funext h)
  · intro h
    exact ⟨inferInstance, inferInstance, fun p ↦
      congrFun ((Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)).mpr h) p⟩

end ModuleCat
