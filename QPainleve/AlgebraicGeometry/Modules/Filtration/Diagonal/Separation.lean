/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint.Basic
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Spec
import QPainleve.Algebra.Module.Filtration.Intersection.Basic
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

variable [Fintype I]

/-- Every common intersection on a field fibre lies in one finite
intersection supplied by the index condition. -/
theorem HasLocalDiagonalIndex.finite_joint_sections (h : HasLocalDiagonalIndex P d e)
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) : Module.Finite K ↥(J K x) := by
  obtain ⟨n, r, hr, -⟩ := hasDiagonalIndex_iff.mp (hasLocalDiagonalIndex_iff.mp h x)
  have := isQuasicoherent_of_subsingleton_spec ((pullback x).obj M)
  rw [hasDiagonalRank_iff_moduleSpecΓ _ (fun i ↦ isQuasicoherent_of_subsingleton_spec _)] at hr
  have := hr.finite
  rw [← Submodule.intersectionStep_def (F K x) (fun _ ↦ -(n : ℤ))] at this
  have : _root_.IsNoetherian K ↥(J K x) :=
    Submodule.isNoetherian_iInf_iInf_of_intersectionStep (fun _ ↦ -(n : ℤ))
  infer_instance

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
