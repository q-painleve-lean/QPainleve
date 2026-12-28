/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Product

/-! # Diagonals with at most two nontrivial components -/

public noncomputable section

open LinearMap Function

namespace Submodule

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (P : ι → Submodule R M)
    {a b : ι} (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))

include ht in
/-- The kernel only sees the two remaining steps. -/
theorem ker_pi_mkQ_of_pair : ker D = P a ⊓ P b := by
  rw [ker_pi, iInf_congr fun i ↦ ker_mkQ (P i)]
  refine le_antisymm (le_inf (iInf_le _ a) (iInf_le _ b)) (le_iInf fun i ↦ ?_)
  by_cases ha : i = a
  · rw [ha]
    exact inf_le_left
  by_cases hb : i = b
  · rw [hb]
    exact inf_le_right
  rw [ht i ha hb]
  exact le_top

private def projectPair (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤) :
    (∀ i, M ⧸ P i) ≃ₗ[R] (M ⧸ P a) × (M ⧸ P b) :=
  LinearEquiv.ofBijective ((LinearMap.proj a).prod (LinearMap.proj b)) (by
    classical
    constructor
    · intro x y he
      funext i
      by_cases ha : i = a
      · subst i
        exact congrArg Prod.fst he
      by_cases hb : i = b
      · subst i
        exact congrArg Prod.snd he
      have : Subsingleton (M ⧸ P i) := by rw [ht i ha hb]; infer_instance
      exact Subsingleton.elim _ _
    · rintro ⟨x, y⟩
      refine ⟨Pi.single a x + Pi.single b y, ?_⟩
      simp [hab, Ne.symm hab])

/-- The cokernel can be computed without deleting or renumbering the
trivial quotient coordinates. -/
def cokernelPiMkQEquivOfPair (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤) :
    ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ≃ₗ[R] M ⧸ (P a ⊔ P b) :=
  Quotient.equiv _ _ (projectPair P hab ht) (by rw [← range_comp]; rfl) ≪≫ₗ
    cokernelProdMkQEquiv (P a) (P b)

@[simp] theorem cokernelPiMkQEquivOfPair_mk (x : ι → M) :
    cokernelPiMkQEquivOfPair P hab ht (Quotient.mk fun i ↦ Quotient.mk (x i)) =
      Quotient.mk (x b - x a) := by
  rw [cokernelPiMkQEquivOfPair, LinearEquiv.trans_apply, Quotient.equiv_apply]
  exact cokernelProdMkQEquiv_mk (P a) (P b) (x a) (x b)

end Submodule
