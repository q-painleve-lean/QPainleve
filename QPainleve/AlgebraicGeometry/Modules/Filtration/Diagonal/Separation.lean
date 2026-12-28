/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import QPainleve.Algebra.Category.ModuleCat.Functor.Subobject
import QPainleve.LinearAlgebra.End.TwistedCommute.Determinant

/-! # The common intersection on field fibres

One finite kernel suffices for the determinant obstruction. The argument
does not use the ranks of the individual grades or exhaustiveness.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*}
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

local notation "G" K:arg => moduleSpecΓFunctor (R := CommRingCat.of K)
local notation "F" K:arg x:arg => fun i n ↦ LinearMap.range
  (ModuleCat.Hom.hom (CategoryTheory.Functor.map (G K) (Subobject.arrow (pulled x (P i n)))))

local notation "J" K:arg x:arg => ⨅ i, ⨅ n, (F K x) i n

/-- Test geometric joint separation in the same section spaces as stability.
One must first pull back the individual steps. -/
theorem jointlySeparated_iff_sections :
    JointlySeparated P ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        (J K x) = ⊥ := by
  rw [jointlySeparated_iff]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  rw [← ((G K).subobjectRangeOrderIso ((pullback x).obj M)).injective.eq_iff]
  simp only [OrderIso.map_iInf, OrderIso.map_bot,
    CategoryTheory.Functor.subobjectRangeOrderIso_apply]

variable [Fintype I]

/-- Every common intersection on a field fibre lies in one finite
intersection supplied by the index condition. -/
theorem HasLocalDiagonalIndex.finite_joint_sections (h : HasLocalDiagonalIndex P d e)
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) : Module.Finite K ↥(J K x) := by
  obtain ⟨n, r, hr, -⟩ := hasDiagonalIndex_iff.mp (hasLocalDiagonalIndex_iff.mp h x)
  rw [hasDiagonalRank_iff_moduleSpecΓ] at hr
  have := hr.finite
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective
    (show (J K x) ≤ ⨅ i, (F K x) i (-(n : ℤ)) from
      iInf_mono fun i ↦ iInf_le _ (-(n : ℤ))))

/-- Two injective operators on the common intersection with an
infinite-order commutation factor force joint separation. It suffices
to have such operators separately at each geometric point. -/
theorem HasLocalDiagonalIndex.jointlySeparated (h : HasLocalDiagonalIndex P d e)
    (ht : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      ∃ (q : K) (B U : Module.End K ((G K).obj ((pullback x).obj M))),
        ¬ IsOfFinOrder q ∧ Set.InjOn B ↑(J K x) ∧ Set.InjOn U ↑(J K x) ∧
        (∀ z ∈ (J K x), B (U z) = q • U (B z)) ∧
        (J K x) ≤ (J K x).comap B ∧ (J K x) ≤ (J K x).comap U) :
    JointlySeparated P := by
  rw [jointlySeparated_iff_sections]
  intro K _ _ x
  have := h.finite_joint_sections x
  obtain ⟨q, B, U, hq, hb, hu, he, hB, hU⟩ := ht x
  exact LinearMap.eq_bot_of_twisted_commute hb hu he hB hU hq

end AlgebraicGeometry.Scheme.Modules.Filtration
