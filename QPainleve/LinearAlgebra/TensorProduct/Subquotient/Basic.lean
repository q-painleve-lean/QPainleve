/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
public import QPainleve.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! # Module structures on subquotients after scalar extension -/

public noncomputable section

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type*) [Ring S] [Algebra R S]

open TensorProduct

/-- The canonical comparison from the tensor of an interval to the interval
of the extended images, even when the numerator no longer embeds. -/
def baseChangeMap (P Q : Submodule R M) :
    S ⊗[R] P.Subquotient Q →ₗ[S] (P.baseChange S).Subquotient (Q.baseChange S) :=
  letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
  let f := (Q.comap P.subtype).mkQ
  let q := (Q.baseChange S).comap (P.baseChange S).subtype
  let g := q.mkQ ∘ₗ P.toBaseChange S
  have h : LinearMap.ker (f.baseChange S) ≤ LinearMap.ker g := by
    unfold g
    rw [LinearMap.ker_comp, ker_mkQ, LinearMap.ker_baseChange_of_surjective S f
      (mkQ_surjective _), baseChange_le_iff_le_comap]
    intro x hx
    exact tmul_mem_baseChange_of_mem (1 : S) (p := Q)
      ((ker_mkQ (Q.comap P.subtype)).le hx : (x : M) ∈ Q)
  (f.baseChange S).liftOfSurjective (M₃ := ↥(P.baseChange S) ⧸ q)
    (LinearMap.baseChange_surjective S (mkQ_surjective (Q.comap P.subtype))) ⟨g, h⟩

@[simp] theorem baseChangeMap_tmul_mk (P Q : Submodule R M) (s : S) (x : P) :
    baseChangeMap S P Q (s ⊗ₜ[R] Quotient.mk x) =
      Quotient.mk ⟨s ⊗ₜ[R] (x : M), tmul_mem_baseChange_of_mem s x.property⟩ := by
  rw [baseChangeMap, ← mkQ_apply, ← LinearMap.baseChange_tmul,
    LinearMap.equivOfSurjective_apply, LinearMap.comp_apply, mkQ_apply]
  exact congrArg _ (Subtype.ext (coe_toBaseChange_tmul ..))

/-- The comparison onto the interval of extended images is always surjective. -/
theorem baseChangeMap_surjective (P Q : Submodule R M) :
    Function.Surjective (baseChangeMap S P Q) := by
  rw [baseChangeMap, LinearMap.liftOfSurjective_surjective_iff]
  exact (mkQ_surjective _).comp (P.toBaseChange_surjective S)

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
