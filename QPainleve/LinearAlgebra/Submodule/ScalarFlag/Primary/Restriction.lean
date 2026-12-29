/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.ScalarStep
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-! # The induced flag on a generalized eigenspace -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ : R} {Q : Submodule R M}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

section

variable {n : ℕ} {c : Fin n → R} {F : Fin (n + 1) → Submodule R M}
    (hm : Monotone F) (h₀ : F 0 = Q)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)

include hm h₀ hs

/-- Surjectivity modulo the chosen primary component at the bottom
propagates through all intermediate steps. -/
theorem _root_.Monotone.le_map_sup_maxGenEigenspace (hQ : Q ≤ Q.map D ⊔ E)
    (j : Fin (n + 1)) (hd : ∀ t, t.succ ≤ j → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ)) :
    F j ≤ (F j).map D ⊔ E := by
  induction j using Fin.induction with
  | zero => rwa [h₀]
  | succ i ih =>
    exact (F i.succ).le_map_sup_maxGenEigenspace_of_scalar (hm (Fin.castSucc_le_succ i))
      (hs i) (ih fun t ht ↦ hd t (ht.trans (Fin.castSucc_le_succ i))) (hd i le_rfl)

/-- The inclusion of the primary part induces an equivalence on each
successive quotient whose scalar differs from `μ` by a nilpotent. -/
noncomputable def _root_.Monotone.primaryGradeEquiv (hQ : Q ≤ Q.map D ⊔ E)
    (i : Fin n) (hd : ∀ t, t < i → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : IsNilpotent (c i - μ)) :
    (F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E) ≃ₗ[R]
      (F i.succ).Subquotient (F i.castSucc) :=
  infSubquotientEquivOfLeSup (hm (Fin.castSucc_le_succ i))
    ((F i.succ).le_sup_maxGenEigenspace_of_scalar (hm (Fin.castSucc_le_succ i)) (hs i)
      (hm.le_map_sup_maxGenEigenspace h₀ hs hQ i.castSucc fun t ht ↦
        hd t (Fin.succ_le_castSucc_iff.mp ht)) hi)

@[simp] theorem _root_.Monotone.primaryGradeEquiv_mk (hQ : Q ≤ Q.map D ⊔ E)
    (i : Fin n) (hd : ∀ t, t < i → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : IsNilpotent (c i - μ)) (x : ↥(F i.succ ⊓ E)) :
    hm.primaryGradeEquiv h₀ hs hQ i hd hi (Quotient.mk x) = Quotient.mk (inclusion inf_le_left x) :=
  infSubquotientEquivOfLeSup_apply_mk _ _ x

@[simp] theorem _root_.Monotone.primaryGradeEquiv_symm_mk (hQ : Q ≤ Q.map D ⊔ E)
    (i : Fin n) (hd : ∀ t, t < i → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : IsNilpotent (c i - μ)) (x : ↥(F i.succ ⊓ E)) :
    (hm.primaryGradeEquiv h₀ hs hQ i hd hi).symm (Quotient.mk (inclusion inf_le_left x)) =
      Quotient.mk x := by
  rw [← hm.primaryGradeEquiv_mk h₀ hs hQ i hd hi, LinearEquiv.symm_apply_apply]

end

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F)

include H

/-- Intersect with the generalized eigenspace. Keep the original order
and every occurrence of the chosen eigenvalue. Other steps have rank
zero. A nilpotent difference is allowed at each retained occurrence. -/
theorem inf_maxGenEigenspace (p : Fin n → Prop) [DecidablePred p]
    (hQ : (∃ i, p i ∧ d i ≠ 0) → Q ≤ Q.map D ⊔ E)
    (hp : ∀ i, p i → IsNilpotent (c i - μ)) (hu : ∀ i, ¬ p i → IsUnit (c i - μ)) :
    IsScalarFlag T c (fun i ↦ if p i then d i else 0) (Q ⊓ E) (P ⊓ E) (fun j ↦ F j ⊓ E) := by
  have hd (i) (t : Fin n) (_ : t < i) : IsNilpotent (c t - μ) ∨ IsUnit (c t - μ) :=
    (em (p t)).imp (hp t) (hu t)
  have e (i : Fin n) (hi : p i ∧ d i ≠ 0) :=
    H.monotone.primaryGradeEquiv H.first H.scalar (hQ ⟨i, hi⟩) i (hd i) (hp i hi.1)
  have he (i) (hi : ¬ (p i ∧ d i ≠ 0)) :
      Subsingleton ((F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E)) := by
    apply Subquotient.subsingleton_iff.mpr
    by_cases h : p i
    · rw [H.eq_of_rank_eq_zero (not_not.mp fun hd ↦ hi ⟨h, hd⟩)]
    exact ((F i.succ).inf_maxGenEigenspace_eq_of_scalar
      (H.monotone (Fin.castSucc_le_succ i)) (H.scalar i) (hu i h)).le
  have hf (i : Fin n) := H.finite i
  have hg (i : Fin n) := H.projective i
  refine ⟨by rw [H.first], by rw [H.last], fun _ _ h ↦ inf_le_inf_right _ (H.monotone h),
    fun i ↦ ?_, fun i ↦ ?_, fun i q ↦ ?_, fun i x hx ↦ ?_⟩
  · by_cases hi : p i ∧ d i ≠ 0
    · exact Module.Finite.equiv (e i hi).symm
    · have := he i hi
      infer_instance
  · by_cases hi : p i ∧ d i ≠ 0
    · exact Module.Projective.of_equiv' (e i hi).symm
    · have := he i hi
      infer_instance
  · by_cases hi : p i ∧ d i ≠ 0
    · rw [ite_eq_left hi.1]
      exact (congrFun (Module.rankAtStalk_eq_of_equiv (e i hi)) q).trans (H.rank i q)
    have := he i hi
    rw [Module.rankAtStalk_eq_zero_of_subsingleton]
    split
    · exact (not_not.mp fun hd ↦ hi ⟨by assumption, hd⟩).symm
    · rfl
  · exact ⟨H.scalar i x hx.1, (E).sub_mem
      (mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ hx.2) ((E).smul_mem _ hx.2)⟩

end IsScalarFlag

end Submodule
