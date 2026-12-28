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
    {T : Module.End R M} {μ : R} {Q P : Submodule R M}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F)

include H

/-- Surjectivity modulo the chosen primary component at the bottom
propagates through all intermediate steps. -/
theorem le_map_sup_maxGenEigenspace (hQ : Q ≤ Q.map D ⊔ E)
    (j : Fin (n + 1)) (hd : ∀ t, t.succ ≤ j → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ)) :
    F j ≤ (F j).map D ⊔ E := by
  induction j using Fin.induction with
  | zero => rwa [H.first]
  | succ i ih =>
    exact le_map_sup_maxGenEigenspace_of_scalar (H.monotone (Fin.castSucc_le_succ i))
      (H.scalar i) (ih fun t ht ↦ hd t (ht.trans (Fin.castSucc_le_succ i))) (hd i le_rfl)

/-- The inclusion of the primary part induces an equivalence on each
successive quotient whose scalar differs from `μ` by a nilpotent. -/
noncomputable def primaryGradeEquiv (hQ : Q ≤ Q.map D ⊔ E)
    (i : Fin n) (hd : ∀ t, t < i → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : IsNilpotent (c i - μ)) :
    (F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E) ≃ₗ[R]
      (F i.succ).Subquotient (F i.castSucc) :=
  infSubquotientEquivOfLeSup (H.monotone (Fin.castSucc_le_succ i))
    (le_sup_maxGenEigenspace_of_scalar (H.monotone (Fin.castSucc_le_succ i)) (H.scalar i)
      (H.le_map_sup_maxGenEigenspace hQ i.castSucc fun t ht ↦
        hd t (Fin.succ_le_castSucc_iff.mp ht)) hi)

@[simp] theorem primaryGradeEquiv_mk (hQ : Q ≤ Q.map D ⊔ E)
    (i : Fin n) (hd : ∀ t, t < i → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : IsNilpotent (c i - μ)) (x : ↥(F i.succ ⊓ E)) :
    H.primaryGradeEquiv hQ i hd hi (Quotient.mk x) = Quotient.mk (inclusion inf_le_left x) :=
  infSubquotientEquivOfLeSup_apply_mk _ _ x

@[simp] theorem primaryGradeEquiv_symm_mk (hQ : Q ≤ Q.map D ⊔ E)
    (i : Fin n) (hd : ∀ t, t < i → IsNilpotent (c t - μ) ∨ IsUnit (c t - μ))
    (hi : IsNilpotent (c i - μ)) (x : ↥(F i.succ ⊓ E)) :
    (H.primaryGradeEquiv hQ i hd hi).symm (Quotient.mk (inclusion inf_le_left x)) =
      Quotient.mk x := by
  rw [← H.primaryGradeEquiv_mk hQ i hd hi, LinearEquiv.symm_apply_apply]

/-- Intersect with the generalized eigenspace. Keep the original order
and every occurrence of the chosen eigenvalue. Other steps have rank
zero. A nilpotent difference is allowed at each retained occurrence. -/
theorem inf_maxGenEigenspace (hQ : Q ≤ Q.map D ⊔ E)
    (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i, p i → IsNilpotent (c i - μ)) (hu : ∀ i, ¬ p i → IsUnit (c i - μ)) :
    IsScalarFlag T c (fun i ↦ if p i then d i else 0) (Q ⊓ E) (P ⊓ E) (fun j ↦ F j ⊓ E) := by
  have hd (i) (t : Fin n) (_ : t < i) : IsNilpotent (c t - μ) ∨ IsUnit (c t - μ) :=
    (em (p t)).imp (hp t) (hu t)
  have he (i) (hi : ¬ p i) : Subsingleton ((F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E)) :=
    Subquotient.subsingleton_iff.mpr (inf_maxGenEigenspace_eq_of_scalar
      (H.monotone (Fin.castSucc_le_succ i)) (H.scalar i) (hu i hi)).le
  have hf (i : Fin n) := H.finite i
  have hg (i : Fin n) := H.projective i
  refine ⟨by rw [H.first], by rw [H.last], fun _ _ h ↦ inf_le_inf_right _ (H.monotone h),
    fun i ↦ ?_, fun i ↦ ?_, fun i q ↦ ?_, fun i x hx ↦ ?_⟩
  · by_cases hi : p i
    · exact Module.Finite.equiv (H.primaryGradeEquiv hQ i (hd i) (hp i hi)).symm
    · have := he i hi
      infer_instance
  · by_cases hi : p i
    · exact Module.Projective.of_equiv' (H.primaryGradeEquiv hQ i (hd i) (hp i hi)).symm
    · have := he i hi
      infer_instance
  · split
    next hi =>
      exact (congrFun (Module.rankAtStalk_eq_of_equiv (H.primaryGradeEquiv hQ i (hd i)
        (hp i hi))) q).trans (H.rank i q)
    next hi =>
      have := he i hi
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]
      rfl
  · exact ⟨H.scalar i x hx.1, (E).sub_mem
      (mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ hx.2) ((E).smul_mem _ hx.2)⟩

end IsScalarFlag

end Submodule
