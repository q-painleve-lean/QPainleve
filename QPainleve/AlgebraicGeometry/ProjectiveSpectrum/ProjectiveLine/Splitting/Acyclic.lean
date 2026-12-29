/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Splitting.Detection
import QPainleve.AlgebraicGeometry.Cohomology.Free
import QPainleve.AlgebraicGeometry.Cohomology.LongExactSequence
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology

/-! # Evaluation sequences on the projective line over a field -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- A vector bundle on the projective line with no cohomology in degrees
zero and one becomes trivial after twisting by one. -/
theorem exists_iso_tensor_one_free_of_subsingleton_cohomology
    {M : (P).Modules} (hM : isFiniteLocallyFree P M)
    (h₀ : Subsingleton (Cohomology M 0)) (h₁ : Subsingleton (Cohomology M 1)) :
    ∃ n : ℕ, Nonempty (M ⊗ 𝒪(1) ≅ SheafOfModules.free (ULift.{u} (Fin n))) := by
  let L : InvertibleSheaf P := ⟨𝒪(1), inferInstance⟩
  let E : FiniteLocallyFreeSheaf P :=
    ⟨M ⊗ 𝒪(1), (isFiniteLocallyFree P).prop_tensor hM
      ((P).isInvertible_le_isFiniteLocallyFree _ L.property)⟩
  obtain ⟨n, hn⟩ := E.exists_isConstantRank
  let a : 𝒪(1) ⊗ 𝒪(-1) ≅ 𝟙_ (P).Modules :=
    Proj.twistingSheaf.tensorObjIso (coord k) (coord_mem k)
      (iSup_basicOpen_coord_eq_top k) 1 (-1) ≪≫
      eqToIso (congrArg (Proj.twistingSheaf 𝒜) (add_neg_cancel (1 : ℤ))) ≪≫
      (Proj.unitIsoTwistingSheafZero 𝒜).symm
  let e : (M ⊗ 𝒪(1)) ⊗ 𝒪(-1) ≅ M := (α_ M _ _) ≪≫ (tensorLeft M).mapIso a ≪≫ ρ_ M
  have h := nonempty_iso_free_iff (k := k) (n := n) ⟨E, hn⟩
  rw [FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj] at h
  refine ⟨n, h.mpr ?_⟩
  have h₀' := (subsingleton_cohomology_congr e 0).mpr h₀
  have := (subsingleton_cohomology_congr e 1).mpr h₁
  exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩

end TauCeti.AlgebraicGeometry.projectiveLine

open TauCeti.AlgebraicGeometry.projectiveLine

/-- For a short exact sequence whose middle term is finite free, bijectivity
on global sections makes the first term a direct sum of copies of `𝒪(-1)`.
The number of summands is allowed to be zero. -/
theorem CategoryTheory.ShortComplex.ShortExact.exists_iso_tensor_one_free_of_bijective_app_top
    {S : ShortComplex (P).Modules} (hS : S.ShortExact)
    (h₁ : isFiniteLocallyFree P S.X₁) {I : Type u} [Finite I]
    (e : S.X₂ ≅ SheafOfModules.free I) (h : Function.Bijective (S.g.app ⊤)) :
    ∃ n : ℕ, Nonempty (S.X₁ ⊗ 𝒪(1) ≅ SheafOfModules.free (ULift.{u} (Fin n))) := by
  have h₂ := (subsingleton_cohomology_congr e 1).mpr
    (subsingleton_cohomology_free_of_unit I 1
      (subsingleton_cohomology_one_unit_of_iso (Iso.refl P)))
  obtain ⟨h₀, h₁'⟩ := (hS.bijective_app_top_iff_subsingleton_cohomology h₂).mp h
  exact exists_iso_tensor_one_free_of_subsingleton_cohomology h₁ h₀ h₁'
