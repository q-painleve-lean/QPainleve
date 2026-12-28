/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Criterion
import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import QPainleve.Algebra.Category.ModuleCat.Functor.Intersection
import QPainleve.LinearAlgebra.Quotient.Diagonal.Intersection
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Algebra.Category.ModuleCat.Equivalence

/-! # The size of an intersection at a field point -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject
open Submodule (filtrationDiagonal intersectionStep)

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {K : Type u} [Field K] {M : (Spec (.of K)).Modules}
    {I : Type*} [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)
local notation "F" => fun i n ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow (P i n))))

variable (ha : ∀ i, Antitone (P i)) (c : I → ℤ)
    (hg : ∀ i n, n < max 0 (c i) → isVectorBundleOfRank (Spec (.of K)) (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

variable (h : HasDiagonalIndex P d e)

include ha hg h

/-- At every cut of positive expected index, the intersection is nonzero.
No surjectivity at the specified cut is needed. -/
theorem HasDiagonalIndex.iInf_ne_bot
    (hc : 0 < e - ∑ i, c i * (d i : ℤ)) : (⨅ i, P i (c i)) ≠ ⊥ := by
  have hi := (h.section_index ha c hg).2.2
  rw [← hi, Submodule.filtrationDiagonal_def] at hc
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  intro he
  apply Submodule.iInf_ne_bot_of_index_pos hc
  simpa only [OrderIso.map_iInf, OrderIso.map_bot,
    Equivalence.subobjectOrderIsoSubmodule_apply] using!
    congrArg ((G).asEquivalence.symm.subobjectOrderIsoSubmodule M) he

/-- The expected bundle rank of the intersection detects surjectivity
at that cut. A larger dimension records a nonzero cokernel. -/
theorem HasDiagonalIndex.epi_iff_rank {r : ℕ}
    (hr : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    Epi (quotientDiagonal (fun i ↦ P i (c i))) ↔
      isVectorBundleOfRank (Spec (.of K)) r (⨅ i, P i (c i) : Subobject M) := by
  obtain ⟨hk, hq, hi⟩ := h.section_index ha c hg
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  have := isQuasicoherent_of_subsingleton_spec (R := .of K)
    ((⨅ i, P i (c i) : Subobject M) : (Spec (.of K)).Modules)
  rw [epi_quotientDiagonal_iff_surjective,
    isVectorBundleOfRank_iff_of_moduleSpecΓEquiv ((G).iInfLinearEquiv (fun i ↦ P i (c i))),
    Module.finite_projective_rankAtStalk_iff_finrank, ← Submodule.intersectionStep_def (F) c,
    and_iff_right hk, ← Submodule.filtrationDiagonal_def (F) c]
  rw [← hr] at hi
  constructor
  · intro hs
    rw [LinearMap.index_of_surjective hs, Submodule.ker_filtrationDiagonal] at hi
    exact Int.ofNat_inj.mp hi
  · intro hd
    apply LinearMap.surjective_of_index_eq_finrank_ker
    rw [Submodule.ker_filtrationDiagonal, hi, hd]

end AlgebraicGeometry.Scheme.Modules.Filtration
