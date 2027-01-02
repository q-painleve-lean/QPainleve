/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Basic
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import QPainleve.AlgebraicGeometry.Modules.Subobject.Field
import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine.Basic
import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Affine
import QPainleve.Algebra.Category.ModuleCat.Subobject

/-! # The sheaf index condition over a field in terms of any single cut -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject
open Submodule (filtrationDiagonal intersectionStep)

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {K : Type u} [Field K] {M : (Spec (.of K)).Modules}
    {I : Type*} {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)
local notation "F" => fun i n ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow (P i n))))

variable (ha : ∀ i, Antitone (P i))

variable [Fintype I] (c : I → ℤ)
    (hg : ∀ i n, n < max 0 (c i) → isVectorBundleOfRank (Spec (.of K)) (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha hg

/-- The diagonal index gives finite kernel and cokernel and the expected
index at every cut over a field. The initial bound need only exist. -/
theorem HasDiagonalIndex.section_index (h : HasDiagonalIndex P d e) :
    Module.Finite K (intersectionStep (F) c) ∧
    Module.Finite K ((∀ i, (G).obj M ⧸ (F) i (c i)) ⧸
      LinearMap.range (filtrationDiagonal (F) c)) ∧
    (filtrationDiagonal (F) c).index = e - ∑ i, c i * (d i : ℤ) := by
  have := isQuasicoherent_of_subsingleton_spec M
  have hF : ∀ i, Antitone ((F) i) :=
    fun i ↦ ((G).monotone_range_map_arrow M).comp_antitone (ha i)
  have hd i n (hn : n < max 0 (c i)) := (isVectorBundleOfRank_interval_iff _ _).mp (hg i n hn)
  exact ((hasDiagonalIndex_iff_moduleSpecΓ
    (fun _ _ _ ↦ isQuasicoherent_of_subsingleton_spec _)).mp h).index hF c
    (fun i n hn ↦ (hd i n hn).1) (fun i n hn ↦ (hd i n hn).2)

/-- At a field point the sheaf condition on the common lower bound
is equivalent to a linear finite-defect condition at any specified cut.
In particular the zero cut computes the given index, whether or not its
own diagonal is surjective. -/
theorem hasDiagonalIndex_iff_section_index (hex : ∀ i, ⨆ n, P i n = ⊤) :
    HasDiagonalIndex P d e ↔
      Module.Finite K (intersectionStep (F) c) ∧
      Module.Finite K ((∀ i, (G).obj M ⧸ (F) i (c i)) ⧸
        LinearMap.range (filtrationDiagonal (F) c)) ∧
      (filtrationDiagonal (F) c).index = e - ∑ i, c i * (d i : ℤ) := by
  have := isQuasicoherent_of_subsingleton_spec M
  have hF : ∀ i, Antitone ((F) i) :=
    fun i ↦ ((G).monotone_range_map_arrow M).comp_antitone (ha i)
  have hd i n (hn : n < max 0 (c i)) := (isVectorBundleOfRank_interval_iff _ _).mp (hg i n hn)
  rw [hasDiagonalIndex_iff_moduleSpecΓ (fun _ _ _ ↦ isQuasicoherent_of_subsingleton_spec _)]
  exact Submodule.hasDiagonalIndex_iff_index hF c (fun i n hn ↦ (hd i n hn).1)
    (fun i n hn ↦ (hd i n hn).2)
    (fun i ↦ (iSup_sections_eq_top_iff
      (fun _ ↦ isQuasicoherent_of_subsingleton_spec _)).mpr (hex i))

end AlgebraicGeometry.Scheme.Modules.Filtration
