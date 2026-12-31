/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.RingTheory.FittingIdeal.BaseChange
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic

/-!
# The ideal of a submodule inclusion

For submodules `P` and `Q`, use the order-one minors of the image of
`P` in the quotient by `Q`. When this quotient is projective, the ideal
cuts out the base changes on which the image of `P` lies in that of `Q`.
Neither submodule has to remain embedded after scalar extension.
-/

public noncomputable section

open scoped TensorProduct

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (P Q : Submodule R M)

/-- The entries of the image of `P` in the quotient by `Q`. -/
def inclusionIdeal : Ideal R := (P.map Q.mkQ).minorsIdeal 1

/-- The inclusion ideal is computed on the quotient by the target. -/
theorem inclusionIdeal_def : P.inclusionIdeal Q = (P.map Q.mkQ).minorsIdeal 1 := by rfl

/-- Finite generation only requires finiteness of the source and of
the dual of the quotient. -/
theorem inclusionIdeal_fg [Module.Finite R (Module.Dual R (M ⧸ Q))] (hP : P.FG) :
    (P.inclusionIdeal Q).FG :=
  (hP.map Q.mkQ).minorsIdeal_one

/-- A genuine containment makes the ideal vanish, without projectivity. -/
@[simp] theorem inclusionIdeal_eq_bot_of_le (h : P ≤ Q) : P.inclusionIdeal Q = ⊥ := by
  rw [inclusionIdeal, map_mkQ_eq_bot_iff.mpr h, minorsIdeal_bot]

/-- A functional on the ambient module contributes an entry precisely
through its factorization across the target quotient. -/
theorem inclusionIdeal_le_iff_forall {I : Ideal R} :
    P.inclusionIdeal Q ≤ I ↔ ∀ φ : M →ₗ[R] R, Q ≤ LinearMap.ker φ → ∀ x ∈ P, φ x ∈ I := by
  rw [inclusionIdeal, minorsIdeal_one_le_iff]
  constructor
  · intro h φ hφ x hx
    exact h (Q.liftQ φ hφ) _ (mem_map_of_mem hx)
  · rintro h ψ _ ⟨x, hx, rfl⟩
    exact h (ψ.comp Q.mkQ) ((ker_mkQ Q).ge.trans (LinearMap.ker_le_ker_comp _ _)) x hx

/-- An element of the inclusion ideal is a finite linear combination of values on
`P` of functionals vanishing on `Q`. -/
theorem mem_inclusionIdeal_iff {r : R} :
    r ∈ inclusionIdeal P Q ↔
      ∃ l : {a : R | ∃ φ : M →ₗ[R] R, Q ≤ LinearMap.ker φ ∧ ∃ x ∈ P, φ x = a} →₀ R,
        Finsupp.linearCombination R (↑) l = r := by
  rw [← Finsupp.mem_span_iff_linearCombination]
  refine SetLike.ext_iff.mp ?_ r
  apply eq_of_forall_ge_iff
  intro I
  rw [inclusionIdeal_le_iff_forall, Submodule.span_le]
  constructor
  · rintro h _ ⟨φ, hφ, x, hx, rfl⟩
    exact h φ hφ x hx
  · intro h φ hφ x hx
    exact h ⟨φ, hφ, x, hx, rfl⟩

/-- An equivalence transports both submodules without changing their
inclusion ideal. -/
@[simp] theorem inclusionIdeal_map_equiv {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    (P.map e.toLinearMap).inclusionIdeal (Q.map e.toLinearMap) = P.inclusionIdeal Q := by
  let g := Quotient.equiv Q (Q.map e.toLinearMap) e rfl
  have he : (Q.map e.toLinearMap).mkQ.comp e.toLinearMap = g.toLinearMap.comp Q.mkQ := rfl
  rw [inclusionIdeal, ← Submodule.map_comp, he, Submodule.map_comp, minorsIdeal_map_equiv,
    inclusionIdeal]

/-- Every containment after scalar extension forces the original ideal to
vanish in the target ring. This direction requires no projectivity. -/
theorem inclusionIdeal_le_ker_of_baseChange_le {S : Type*} [Semiring S] [Algebra R S]
    (h : P.baseChange S ≤ Q.baseChange S) :
    P.inclusionIdeal Q ≤ RingHom.ker (algebraMap R S) := by
  rw [inclusionIdeal_le_iff_forall]
  intro φ hφ x hx
  have hx' := baseChange_apply_mem_baseChange (f := φ) (Q := ⊥) (fun _ hw ↦ hφ hw)
    (h (tmul_mem_baseChange_of_mem (1 : S) hx))
  rw [baseChange_bot, mem_bot, LinearMap.baseChange_tmul] at hx'
  simpa [Algebra.smul_def] using congrArg (TensorProduct.rid R S) hx'

/-- To detect containment over the original ring it suffices that
functionals separate points of the target quotient. -/
theorem inclusionIdeal_eq_bot_iff (hi : Function.Injective (Module.Dual.eval R (M ⧸ Q))) :
    P.inclusionIdeal Q = ⊥ ↔ P ≤ Q := by
  rw [inclusionIdeal, minorsIdeal_one_eq_bot_iff hi, map_mkQ_eq_bot_iff]

variable [Module.Projective R (M ⧸ Q)]

/-- The smallest ideal modulo which `P` is contained in `Q`. -/
theorem inclusionIdeal_le_iff {I : Ideal R} :
    P.inclusionIdeal Q ≤ I ↔ P ≤ I • ⊤ ⊔ Q := by
  rw [inclusionIdeal, minorsIdeal_one_le_iff_le_smul_top, map_le_iff_le_comap,
    comap_smul_top_of_surjective _ _ Q.mkQ_surjective, ker_mkQ]

/-- Containment over any test algebra is detected by the inclusion ideal. -/
theorem inclusionIdeal_le_ker_iff (S : Type*) [Semiring S] [Algebra R S] :
    P.inclusionIdeal Q ≤ RingHom.ker (algebraMap R S) ↔ P.baseChange S ≤ Q.baseChange S := by
  refine ⟨fun h ↦ baseChange_le_iff_le_comap.mpr ((P.inclusionIdeal_le_iff Q).mp h |>.trans
    (sup_le (smul_le.mpr ?_) (baseChange_le_iff_le_comap.mp le_rfl))),
    P.inclusionIdeal_le_ker_of_baseChange_le Q⟩
  intro r hr x _
  change (1 : S) ⊗ₜ[R] (r • x) ∈ Q.baseChange S
  rw [TensorProduct.tmul_smul, ← algebraMap_smul S, RingHom.mem_ker.mp hr, zero_smul]
  exact zero_mem _

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Recomputing the inclusion ideal after scalar extension gives the
extended ideal, even for a nonflat extension. -/
@[simp] theorem inclusionIdeal_baseChange :
    (P.baseChange S).inclusionIdeal (Q.baseChange S) =
      Ideal.map (algebraMap R S) (P.inclusionIdeal Q) := by
  rw [inclusionIdeal, inclusionIdeal, ← quotientBaseChangeEquiv_comp_mkQ, Submodule.map_comp,
    minorsIdeal_map_equiv, ← baseChange_map, minorsIdeal_baseChange]

end Submodule
