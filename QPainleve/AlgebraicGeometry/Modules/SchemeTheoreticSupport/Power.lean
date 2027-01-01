/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-! # Uniform thickenings for a finite family of modules -/

public section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- On a quasi-compact scheme, finitely many quasi-coherent modules of finite
type supported on possibly different closed sets are recovered from their
respective thickenings at every sufficiently large common order. -/
theorem exists_forall_isIso_unit_pow_of_support_le {X : Scheme.{u}} [CompactSpace X]
    {ι : Type*} [Finite ι] (I : ι → X.IdealSheafData)
    (hI : ∀ i, ∀ U : X.affineOpens, ((I i).ideal U).FG)
    (M : ι → X.Modules) [∀ i, (M i).IsQuasicoherent]
    (hf : ∀ i, ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M i, U))
    (hs : ∀ i, ((M i).annihilator (hf i)).support ≤ (I i).support) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, ∀ i, IsIso
      ((pullbackPushforwardAdjunction ((I i) ^ m).subschemeι).unit.app (M i)) := by
  choose k hk using fun i ↦ exists_pow_le_of_support_le (hI i) (hs i)
  obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
  refine ⟨b + 1, Nat.succ_pos _, fun m hm i ↦ ?_⟩
  apply isIso_unit_app_of_ker_ideal_le_annihilator
  have he : ((I i) ^ m).subschemeι.ker ≤ (M i).annihilator (hf i) := by
    rw [ker_subschemeι]
    exact ((I i).pow_le_pow_right ((hb (Set.mem_range_self i)).trans
      ((Nat.le_succ b).trans hm))).trans (hk i)
  simpa only [le_def, annihilator_ideal] using he

end AlgebraicGeometry.Scheme.IdealSheafData
