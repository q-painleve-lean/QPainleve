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
propagates through all intermediate steps. Only changes of submodule
require a scalar condition. -/
theorem _root_.Monotone.le_map_sup_maxGenEigenspace (hQ : Q ≤ Q.map D ⊔ E)
    (j : Fin (n + 1))
    (hd : ∀ t : Fin n, t.succ ≤ j → F t.succ ≠ F t.castSucc →
      IsNilpotent (c t - μ) ∨ IsUnit (c t - μ)) :
    F j ≤ (F j).map D ⊔ E := by
  induction j using Fin.induction with
  | zero => rwa [h₀]
  | succ i ih =>
    specialize ih fun t ht ↦ hd t (ht.trans (Fin.castSucc_le_succ i))
    by_cases h : F i.succ = F i.castSucc
    · rwa [h]
    exact (F i.succ).le_map_sup_maxGenEigenspace_of_scalar (hm (Fin.castSucc_le_succ i))
      (hs i) ih (hd i le_rfl h)

omit hs

/-- The inclusion of the primary part induces an equivalence on each
successive quotient. Only a nonstationary step needs lifting and scalar conditions. -/
noncomputable def _root_.Monotone.primaryGradeEquiv (i : Fin n)
    (hs' : F i.succ ≠ F i.castSucc →
      ∀ (k : Fin n) (x : M), x ∈ F k.succ → T x - c k • x ∈ F k.castSucc)
    (hQ : F i.succ ≠ F i.castSucc → Q ≤ Q.map D ⊔ E)
    (hd : F i.succ ≠ F i.castSucc → ∀ t : Fin n, t < i → F t.succ ≠ F t.castSucc →
      IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : F i.succ ≠ F i.castSucc → IsNilpotent (c i - μ)) :
    (F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E) ≃ₗ[R]
      (F i.succ).Subquotient (F i.castSucc) :=
  infSubquotientEquivOfLeSup (hm (Fin.castSucc_le_succ i))
    (by
      by_cases h : F i.succ = F i.castSucc
      · exact h.le.trans le_sup_left
      exact (F i.succ).le_sup_maxGenEigenspace_of_scalar (hm (Fin.castSucc_le_succ i)) (hs' h i)
        (hm.le_map_sup_maxGenEigenspace h₀ (hs' h) (hQ h) i.castSucc fun t ht ↦
          hd h t (Fin.succ_le_castSucc_iff.mp ht)) (hi h))

@[simp] theorem _root_.Monotone.primaryGradeEquiv_mk (i : Fin n)
    (hs' : F i.succ ≠ F i.castSucc →
      ∀ (k : Fin n) (x : M), x ∈ F k.succ → T x - c k • x ∈ F k.castSucc)
    (hQ : F i.succ ≠ F i.castSucc → Q ≤ Q.map D ⊔ E)
    (hd : F i.succ ≠ F i.castSucc → ∀ t : Fin n, t < i → F t.succ ≠ F t.castSucc →
      IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : F i.succ ≠ F i.castSucc → IsNilpotent (c i - μ)) (x : ↥(F i.succ ⊓ E)) :
    hm.primaryGradeEquiv h₀ i hs' hQ hd hi (Quotient.mk x) =
      Quotient.mk (inclusion inf_le_left x) :=
  infSubquotientEquivOfLeSup_apply_mk _ _ x

@[simp] theorem _root_.Monotone.primaryGradeEquiv_symm_mk (i : Fin n)
    (hs' : F i.succ ≠ F i.castSucc →
      ∀ (k : Fin n) (x : M), x ∈ F k.succ → T x - c k • x ∈ F k.castSucc)
    (hQ : F i.succ ≠ F i.castSucc → Q ≤ Q.map D ⊔ E)
    (hd : F i.succ ≠ F i.castSucc → ∀ t : Fin n, t < i → F t.succ ≠ F t.castSucc →
      IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : F i.succ ≠ F i.castSucc → IsNilpotent (c i - μ)) (x : ↥(F i.succ ⊓ E)) :
    (hm.primaryGradeEquiv h₀ i hs' hQ hd hi).symm (Quotient.mk (inclusion inf_le_left x)) =
      Quotient.mk x := by
  rw [← hm.primaryGradeEquiv_mk h₀ i hs' hQ hd hi, LinearEquiv.symm_apply_apply]

end

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F)

include H

/-- Intersect with the generalized eigenspace. Keep the original order
and every occurrence of the chosen eigenvalue. Other steps have rank
zero. Only positive ranks impose a condition on the scalar. -/
theorem inf_maxGenEigenspace (p : Fin n → Prop) [DecidablePred p]
    (hQ : (∃ i, p i ∧ d i ≠ 0) → Q ≤ Q.map D ⊔ E)
    (hp : ∀ i, d i ≠ 0 → p i → IsNilpotent (c i - μ))
    (hu : ∀ i, d i ≠ 0 → ¬ p i → IsUnit (c i - μ)) :
    IsScalarFlag T c (fun i ↦ if p i then d i else 0) (Q ⊓ E) (P ⊓ E) (fun j ↦ F j ⊓ E) := by
  have hd (i) (t : Fin n) (_ : t < i) (ht : F t.succ ≠ F t.castSucc) :
      IsNilpotent (c t - μ) ∨ IsUnit (c t - μ) := by
    have h : d t ≠ 0 := mt H.eq_of_rank_eq_zero ht
    exact (em (p t)).imp (hp t h) (hu t h)
  have e (i : Fin n) (hi : p i ∧ d i ≠ 0) :=
    H.monotone.primaryGradeEquiv H.first i (fun _ ↦ H.scalar) (fun _ ↦ hQ ⟨i, hi⟩)
      (fun _ ↦ hd i) (fun _ ↦ hp i hi.2 hi.1)
  have he (i) (hi : ¬ (p i ∧ d i ≠ 0)) :
      Subsingleton ((F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E)) := by
    apply Subquotient.subsingleton_iff.mpr
    by_cases h : d i = 0
    · rw [H.eq_of_rank_eq_zero h]
    exact ((F i.succ).inf_genEigenspace_eq_of_scalar
      (H.monotone (Fin.castSucc_le_succ i)) (H.scalar i) ⊤ (hu i h fun hp ↦ hi ⟨hp, h⟩)).le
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
