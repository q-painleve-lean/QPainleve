/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
public import QPainleve.LinearAlgebra.TensorProduct.Pi
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Quotient.Basic

/-! # Module structures on subquotients after scalar extension -/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type*) [Ring S] [Algebra R S]

open TensorProduct

/-- Fix the additive group on the ambient tensor product for the quotient maps below. -/
local instance extendedGroup : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup

/-- The canonical comparison from the tensor of an interval to the interval
of the extended images, even when the numerator no longer embeds. -/
def baseChangeMap (P Q : Submodule R M) :
    S ⊗[R] P.Subquotient Q →ₗ[S] (P.baseChange S).Subquotient (Q.baseChange S) :=
  ((Q.comap P.subtype).baseChange S).mapQ ((Q.baseChange S).comap (P.baseChange S).subtype)
    (P.toBaseChange S) (baseChange_le_iff_le_comap.mpr fun x hx ↦ by
      change ((P.toBaseChange S (1 ⊗ₜ[R] x)) : S ⊗[R] M) ∈ Q.baseChange S
      rw [coe_toBaseChange_tmul]
      exact tmul_mem_baseChange_of_mem _ hx) ∘ₗ
    (quotientBaseChangeEquiv S (Q.comap P.subtype)).toLinearMap

/-- The comparison is induced by `toBaseChange` after identifying the tensor
of the quotient with the quotient of the tensor. -/
theorem baseChangeMap_def (P Q : Submodule R M) :
    baseChangeMap S P Q =
      ((Q.comap P.subtype).baseChange S).mapQ ((Q.baseChange S).comap (P.baseChange S).subtype)
        (P.toBaseChange S) (baseChange_le_iff_le_comap.mpr fun x hx ↦ by
          change ((P.toBaseChange S (1 ⊗ₜ[R] x)) : S ⊗[R] M) ∈ Q.baseChange S
          rw [coe_toBaseChange_tmul]
          exact tmul_mem_baseChange_of_mem _ hx) ∘ₗ
        (quotientBaseChangeEquiv S (Q.comap P.subtype)).toLinearMap := (rfl)

/-- The comparison carries the extended quotient projection to the projection
of the extended numerator onto the recomputed subquotient. -/
theorem baseChangeMap_comp_mkQ (P Q : Submodule R M) :
    baseChangeMap S P Q ∘ₗ (Q.comap P.subtype).mkQ.baseChange S =
      ((Q.baseChange S).comap (P.baseChange S).subtype).mkQ ∘ₗ P.toBaseChange S := by
  rw [baseChangeMap, LinearMap.comp_assoc, quotientBaseChangeEquiv_comp_mkQ, mapQ_mkQ]

@[simp] theorem baseChangeMap_tmul_mk (P Q : Submodule R M) (s : S) (x : P) :
    baseChangeMap S P Q (s ⊗ₜ[R] Quotient.mk x) =
      Quotient.mk ⟨s ⊗ₜ[R] (x : M), tmul_mem_baseChange_of_mem s x.property⟩ := by
  rw [baseChangeMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    quotientBaseChangeEquiv_tmul_mk, mapQ_apply]
  exact congrArg _ (Subtype.ext (coe_toBaseChange_tmul ..))

/-- The comparison onto the interval of extended images is always surjective. -/
theorem baseChangeMap_surjective (P Q : Submodule R M) :
    Function.Surjective (baseChangeMap S P Q) := by
  rw [baseChangeMap, LinearMap.coe_comp]
  apply Function.Surjective.comp
  · exact mapQ_surjective _ _ _ _ (P.toBaseChange_surjective S)
  · exact (quotientBaseChangeEquiv S (Q.comap P.subtype)).surjective

/-- The comparison is injective if the numerator stays embedded and
extension of scalars preserves the intersection with the denominator. -/
theorem baseChangeMap_injective {P Q : Submodule R M}
    (hi : Function.Injective (P.subtype.lTensor S))
    (h : (P ⊓ Q).baseChange S = P.baseChange S ⊓ Q.baseChange S) :
    Function.Injective (baseChangeMap S P Q) := by
  let e := (quotEquivOfEq (Q.comap P.subtype) ((P ⊓ Q).comap P.subtype)
    (by simp)).baseChange R S _ _ ≪≫ₗ
    baseChangeSubquotientEquiv hi (.inl inf_le_left) ≪≫ₗ
    quotEquivOfEq _ ((Q.baseChange S).comap (P.baseChange S).subtype) (by simp [h])
  have he : baseChangeMap S P Q = e.toLinearMap := by
    apply LinearMap.ext_one_tmul
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    dsimp only [e]
    rw [baseChangeMap_tmul_mk, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, quotEquivOfEq_mk,
      baseChangeSubquotientEquiv_tmul_mk, quotEquivOfEq_mk]
  rw [he]
  exact e.injective

/-- For comparable submodules the comparison agrees with the usual equivalence
whenever the numerator stays embedded. -/
theorem baseChangeMap_eq_baseChangeSubquotientEquiv {P Q : Submodule R M}
    (hi : Function.Injective (P.subtype.lTensor S)) (h : Q ≤ P ∨ P ≤ Q) :
    baseChangeMap S P Q = (baseChangeSubquotientEquiv hi h).toLinearMap := by
  apply LinearMap.ext_one_tmul
  intro x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp

/-- Specify the canonical quotient module structure when the recomputed grades
occur in a dependent product. -/
scoped instance recomputedGradeModule (P Q : Submodule R M) :
    Module S ((P.baseChange S).Subquotient (Q.baseChange S)) :=
  Submodule.Quotient.module _

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] {P Q : ∀ i, Submodule R (V i)}
    (h : Q ≤ P) (hp : ∀ i, Function.Injective ((P i).subtype.lTensor S))

/-- The tensor of a finite product of intervals is the product of the
recomputed intervals. -/
def piBaseChangeEquiv (h : Q ≤ P) (hp : ∀ i, Function.Injective ((P i).subtype.lTensor S)) :
    S ⊗[R] (∀ i, (P i).Subquotient (Q i)) ≃ₗ[S]
      ∀ i, ((P i).baseChange S).Subquotient ((Q i).baseChange S) :=
  (piRightBaseChange R S _).trans
    (LinearEquiv.piCongrRight fun i ↦ baseChangeSubquotientEquiv (hp i) (Or.inl (h i)))

@[simp] theorem piBaseChangeEquiv_tmul (s : S) (x : ∀ i, (P i).Subquotient (Q i)) (i : ι) :
    piBaseChangeEquiv S h hp (s ⊗ₜ[R] x) i =
      baseChangeSubquotientEquiv (hp i) (Or.inl (h i)) (s ⊗ₜ[R] x i) := by
  simp [piBaseChangeEquiv]

end Submodule.Subquotient
