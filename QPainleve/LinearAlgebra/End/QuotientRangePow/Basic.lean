/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Exact

/-!
# Bases modulo powers of an injective endomorphism

Successive powers of lifts of a basis of the cokernel give a basis modulo
every power. The index need not be finite.
-/

public section

open LinearMap Submodule

namespace Module.End

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] {U : End R M}

/-- Lift the basis of the first quotient and apply the endomorphism up to
order one less than the exponent. -/
theorem exists_basis_quotient_range_pow (hu : Function.Injective U)
    (b : Basis ι R (M ⧸ range U)) (v : ι → M) (hv : ∀ i, (range U).mkQ (v i) = b i)
    (m : ℕ) :
    ∃ B : Basis (Fin m × ι) R (M ⧸ range (U ^ m)),
      ∀ j i, B (j, i) = (range (U ^ m)).mkQ ((U ^ (j : Fin m).val) (v i)) := by
  induction m with
  | zero =>
    have : Subsingleton (M ⧸ range (U ^ 0)) := Submodule.Quotient.subsingleton_iff.mpr
      (by rw [pow_zero]; exact range_id)
    exact ⟨Basis.empty _, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    rw [show U ^ (m + 1) = U ∘ₗ U ^ m from pow_succ' U m]
    let c := Basis.ofExactLift ((U ^ m).cokerToCokerComp_injective U hu)
      ((U ^ m).exact_cokerToCokerComp_factor U) B b ((range (U ∘ₗ U ^ m)).mkQ ∘ v) hv
    let e : Fin (m + 1) × ι ≃ (Fin m × ι) ⊕ ι :=
      (((finSuccEquiv m).prodCongr (Equiv.refl ι)).trans optionProdEquiv).trans (Equiv.sumComm _ _)
    refine ⟨c.reindex e.symm, ?_⟩
    intro j i
    rw [Basis.reindex_apply, Equiv.symm_symm]
    cases j using Fin.cases with
    | zero => exact Basis.ofExactLift_inr ..
    | succ j =>
      change c (.inl (j, i)) = _
      rw [show c (.inl (j, i)) = (U ^ m).cokerToCokerComp U (B (j, i))
        from Basis.ofExactLift_inl .., hB, mkQ_apply, cokerToCokerComp_mk, Fin.val_succ,
        pow_succ' U j.val, mul_apply_eq_comp]
      rfl

end Module.End
