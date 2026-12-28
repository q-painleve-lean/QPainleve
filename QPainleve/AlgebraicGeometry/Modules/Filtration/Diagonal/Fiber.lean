/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Criterion
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup

/-! # The two diagonal defects and the index on every field-valued fibre -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback
open Submodule (filtrationDiagonal intersectionStep)

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

local notation "G" K:arg => moduleSpecΓFunctor (R := CommRingCat.of K)
local notation "F" K:arg x:arg => fun i n ↦ LinearMap.range
  (ModuleCat.Hom.hom (CategoryTheory.Functor.map (G K) (Subobject.arrow (pulled x (P i n)))))

/-- On every field-valued fibre the diagonal has finite kernel and
cokernel and its index is the prescribed affine function of the cut.
This concerns the whole module. Stability tests further subspaces. -/
theorem HasLocalDiagonalIndex.section_index (h : HasLocalDiagonalIndex P d e)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal (F K x) c)) ∧
    Module.Finite K ((∀ i, (G K).obj ((pullback x).obj M) ⧸ (F K x) i (c i)) ⧸
      LinearMap.range (filtrationDiagonal (F K x) c)) ∧
    (filtrationDiagonal (F K x) c).index = e - ∑ i, c i * (d i : ℤ) := by
  rw [Submodule.ker_filtrationDiagonal]
  refine (hasDiagonalIndex_iff_section_index (P := fun i n ↦ pulled x (P i n))
    (fun i ↦ (pulled_mono x).comp_antitone (ha i)) ?_ ?_ c).mp (hasLocalDiagonalIndex_iff.mp h x)
  · intro i n
    exact grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (hex i) x n
      (fun j _ ↦ hg i j)
  · intro i
    rw [← pulled_iSup, hex, pulled_top]

end AlgebraicGeometry.Scheme.Modules.Filtration
