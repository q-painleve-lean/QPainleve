/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-! # Restriction and recovery of flags by the second isomorphism theorem -/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P S : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}

/-- Intersecting a flag with an invariant submodule meeting every
class of the total quotient preserves all scalar and rank data. -/
theorem IsScalarFlag.inf (H : IsScalarFlag T c d Q P F)
    (hs : S ≤ S.comap T) (hp : P ≤ Q ⊔ S) :
    IsScalarFlag T c d (Q ⊓ S) (P ⊓ S) (fun i ↦ F i ⊓ S) := by
  refine H.of_gradeEquiv (by rw [H.first]) (by rw [H.last])
    (fun _ _ h ↦ inf_le_inf_right _ (H.monotone h)) (fun i ↦ ?_) ?_
  · exact (infSubquotientEquivOfLeSup (H.monotone (Fin.castSucc_le_succ i))
      ((H.mem_Icc i.succ).2.trans (hp.trans (sup_le_sup_right (H.mem_Icc i.castSucc).1 S)))).symm
  · intro i x hx
    exact ⟨H.scalar i x hx.1, S.sub_mem (hs hx.2) (S.smul_mem _ hx.2)⟩

/-- Adding an invariant submodule which meets the upper endpoint
only in the lower endpoint preserves the successive quotients. -/
theorem IsScalarFlag.sup (H : IsScalarFlag T c d Q P F)
    (hs : S ≤ S.comap T) (hp : S ⊓ P ≤ Q) :
    IsScalarFlag T c d (S ⊔ Q) (S ⊔ P) (fun i ↦ S ⊔ F i) := by
  have he (j) : (S ⊔ F j) ⊓ P = F j := by
    rw [sup_comm, sup_inf_assoc_of_le _ (H.mem_Icc j).2,
      sup_eq_left.mpr (hp.trans (H.mem_Icc j).1)]
  refine H.of_gradeEquiv (by rw [H.first]) (by rw [H.last])
    (fun _ _ h ↦ sup_le_sup_left (H.monotone h) _) (fun i ↦ ?_) ?_
  · have hb : S ⊔ F i.succ ≤ S ⊔ F i.castSucc ⊔ P :=
      sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right (H.mem_Icc i.succ).2)
    exact (subquotientEquivOfEq _ _ _ _ (he i.castSucc).symm (he i.succ).symm).trans
      (infSubquotientEquivOfLeSup (sup_le_sup_left (H.monotone (Fin.castSucc_le_succ i)) S) hb)
  · intro i x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    rw [map_add, smul_add, add_sub_add_comm]
    exact mem_sup.mpr ⟨_, S.sub_mem (hs hy) (S.smul_mem _ hy), _, H.scalar i z hz, rfl⟩

/-- A flag between Q and P can be read on any invariant S surjecting
onto P modulo Q. Adjoining Q recovers even the intermediate choices
at repeated eigenvalues. -/
def scalarFlagInfEquiv (h : Q ≤ P) (hs : S ≤ S.comap T)
    (hq : Q ≤ Q.comap T) (hp : P ≤ Q ⊔ S) :
    {F // IsScalarFlag T c d Q P F} ≃ {G // IsScalarFlag T c d (Q ⊓ S) (P ⊓ S) G} where
  toFun F := ⟨_, F.property.inf hs hp⟩
  invFun G := ⟨fun i ↦ Q ⊔ G.val i, by
    have H := G.property.sup hq (by rw [← inf_assoc, inf_eq_left.mpr h])
    have he : Q ⊔ (P ⊓ S) = P := by
      rw [inf_comm P, ← sup_inf_assoc_of_le _ h, inf_eq_right.mpr hp]
    rwa [sup_inf_self, he] at H⟩
  left_inv F := by
    ext1
    funext j
    have hj := F.property.mem_Icc j
    have e := (infIccOrderIsoIccSup S Q).apply_symm_apply
      ⟨F.val j, hj.1, hj.2.trans (hp.trans_eq (sup_comm Q S))⟩
    change Q ⊔ (F.val j ⊓ S) = F.val j
    rw [sup_comm, inf_comm]
    exact congrArg Subtype.val e
  right_inv G := by
    ext1
    funext j
    have hj := G.property.mem_Icc j
    have e := (infIccOrderIsoIccSup S Q).symm_apply_apply
      ⟨G.val j, (inf_comm S Q).le.trans hj.1, hj.2.trans inf_le_right⟩
    change (Q ⊔ G.val j) ⊓ S = G.val j
    rw [inf_comm, sup_comm]
    exact congrArg Subtype.val e

variable (h : Q ≤ P) (hs : S ≤ S.comap T) (hq : Q ≤ Q.comap T) (hp : P ≤ Q ⊔ S)

@[simp] theorem scalarFlagInfEquiv_apply (A : {F // IsScalarFlag T c d Q P F}) (j) :
    (scalarFlagInfEquiv h hs hq hp A).val j = A.val j ⊓ S := by rfl

@[simp] theorem scalarFlagInfEquiv_symm_apply
    (B : {G // IsScalarFlag T c d (Q ⊓ S) (P ⊓ S) G}) (j) :
    ((scalarFlagInfEquiv h hs hq hp).symm B).val j = Q ⊔ B.val j := by rfl

end Submodule
