/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import QPainleve.AlgebraicGeometry.Modules.Subobject.Field
import TauCeti.Algebra.Category.ModuleCat.Equivalence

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

variable (ha : ∀ i, Antitone (P i)) (hg : ∀ i n, isVectorBundleOfRank (Spec (.of K)) (d i)
    (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha in
private theorem antitone_sections (i : I) : Antitone ((F) i) := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  simpa only [Function.comp_def, Equivalence.subobjectOrderIsoSubmodule_apply] using!
    ((G).asEquivalence.symm.subobjectOrderIsoSubmodule M).monotone.comp_antitone (ha i)

variable [Fintype I]

include ha hg

/-- The diagonal index gives finite kernel and cokernel and the expected
index at every cut over a field. The initial bound need only exist. -/
theorem HasDiagonalIndex.section_index (h : HasDiagonalIndex P d e) (c : I → ℤ) :
    Module.Finite K (intersectionStep (F) c) ∧
    Module.Finite K ((∀ i, (G).obj M ⧸ (F) i (c i)) ⧸
      LinearMap.range (filtrationDiagonal (F) c)) ∧
    (filtrationDiagonal (F) c).index = e - ∑ i, c i * (d i : ℤ) := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  have hF := antitone_sections ha
  have hd i n := (isVectorBundleOfRank_interval_iff _ _).mp (hg i n)
  obtain ⟨n, hn⟩ := h.exists_lower ha hg
  let l := c ⊓ fun _ ↦ -(n : ℤ)
  obtain ⟨r, hr, hir⟩ := hn l inf_le_right
  rw [hasDiagonalRank_iff_moduleSpecΓ, Submodule.hasDiagonalRank_iff_finrank,
    ← Submodule.intersectionStep_def (F) l, ← Submodule.filtrationDiagonal_def (F) l] at hr
  exact (Submodule.index_filtrationDiagonal_iff_of_surjective hF (d := d) (e := e)
    (l := l) (c := c) inf_le_left (fun i n _ ↦ (hd i n).1) (fun i n _ ↦ (hd i n).2)
    hr.1 hr.2.1).mpr (hr.2.2.symm ▸ hir)

/-- At a field point the sheaf condition on the common lower bound
is equivalent to a linear finite-defect condition at any specified cut.
In particular the zero cut computes the given index, whether or not its
own diagonal is surjective. -/
theorem hasDiagonalIndex_iff_section_index (hex : ∀ i, ⨆ n, P i n = ⊤) (c : I → ℤ) :
    HasDiagonalIndex P d e ↔
      Module.Finite K (intersectionStep (F) c) ∧
      Module.Finite K ((∀ i, (G).obj M ⧸ (F) i (c i)) ⧸
        LinearMap.range (filtrationDiagonal (F) c)) ∧
      (filtrationDiagonal (F) c).index = e - ∑ i, c i * (d i : ℤ) := by
  refine ⟨fun h ↦ h.section_index ha hg c, ?_⟩
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  have hF := antitone_sections ha
  have ht (i : I) : ⨆ n, (F) i n = ⊤ := by
    simpa only [OrderIso.map_iSup, OrderIso.map_top,
      Equivalence.subobjectOrderIsoSubmodule_apply] using!
      congrArg ((G).asEquivalence.symm.subobjectOrderIsoSubmodule M) (hex i)
  have hd i n := (isVectorBundleOfRank_interval_iff _ _).mp (hg i n)
  rw [Submodule.index_filtrationDiagonal_iff hF (fun i n ↦ (hd i n).1)
    (d := d) (fun i n ↦ (hd i n).2) ht c]
  simp only [Submodule.filtrationDiagonal_def]
  rintro ⟨n, -, hs, hf, he⟩
  refine hasDiagonalIndex_iff.mpr ⟨n, _, ?_, he⟩
  rw [hasDiagonalRank_iff_moduleSpecΓ, Submodule.hasDiagonalRank_iff_finrank,
    ← Submodule.intersectionStep_def (F) (fun _ ↦ -(n : ℤ))]
  exact ⟨hs, hf, rfl⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
