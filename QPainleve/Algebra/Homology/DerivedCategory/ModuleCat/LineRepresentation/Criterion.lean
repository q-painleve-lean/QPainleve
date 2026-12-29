/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.SingleDegree
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Geometric
public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Presentation

/-! # Recognition of derived line representations on the base

Only the complex on the base has to be perfect. The coefficient algebra
may be noncommutative, and the recovered module need not be projective
over that algebra.
-/

public section

open CategoryTheory TauCeti TauCeti.DerivedDeRham ModuleCat

universe u v w w'

namespace DerivedCategory

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (K : DerivedCategory (ModuleCat.{u} A)) (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)

/-- A derived module is a line over the base in one degree precisely
when it is represented in that degree by an ordinary module which is
invertible after restriction of scalars. -/
theorem singleDegreeProperty_one_restrictScalars_iff :
    singleDegreeProperty R j 1 ((F).mapDerivedCategory.obj K) ↔
      ∃ M : ModuleCat.{u} A, Module.Invertible R ((F).obj M) ∧
        Nonempty (K ≅ (singleFunctor _ j).obj M) := by
  rw [singleDegreeProperty_one_iff]
  simpa only [invertibleModules_iff] using
    (F).exists_iso_singleFunctor_mapDerivedCategory_obj_iff (invertibleModules R) K j

/-- The character of a derived line representation is unique, even
over a nonreduced base and with no global generator for the line. -/
theorem singleDegreeProperty_one_restrictScalars_iff_existsUnique :
    singleDegreeProperty R j 1 ((F).mapDerivedCategory.obj K) ↔
      ∃! χ : A →ₐ[R] R, ∃ L : ModuleCat.{u} R, Module.Invertible R L ∧
        Nonempty (K ≅ (singleFunctor _ j).obj ((restrictScalars (χ : A →+* R)).obj L)) := by
  rw [singleDegreeProperty_one_restrictScalars_iff]
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    obtain ⟨χ, ⟨L, hL, ⟨a⟩⟩, hu⟩ := (invertible_restrictScalars_iff_existsUnique R M).mp hM
    refine ⟨χ, ⟨L, hL, ⟨e ≪≫ (singleFunctor _ j).mapIso a⟩⟩, ?_⟩
    rintro ψ ⟨N, hN, ⟨b⟩⟩
    exact hu ψ ⟨N, hN, ⟨(singleFunctor _ j).preimageIso (e.symm ≪≫ b)⟩⟩
  rintro ⟨χ, ⟨L, hL, e⟩, -⟩
  exact ⟨_, invertible_restrictScalars_character χ L, e⟩

/-- Geometric reconstruction over an affine base. For a complex
perfect over the base a unique character and a line in degree `j`
exist exactly when the derived geometric fibres have dimension one
in that degree and vanish in the others. -/
theorem existsUnique_character_iff_geometric (hK : IsPerfect R ((F).mapDerivedCategory.obj K)) :
    (∃! χ : A →ₐ[R] R, ∃ L : ModuleCat.{u} R, Module.Invertible R L ∧
      Nonempty (K ≅ (singleFunctor _ j).obj ((restrictScalars (χ : A →+* R)).obj L))) ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (g : R →+* k) (i : ℤ),
        ((F).mapDerivedCategory.obj K).fieldHomologyRank g i = if i = j then 1 else 0 := by
  rw [← singleDegreeProperty_one_restrictScalars_iff_existsUnique,
    singleDegreeProperty_iff_geometric _ hK]
  simp only [Nat.cast_one]

end DerivedCategory
