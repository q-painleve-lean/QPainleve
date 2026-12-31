/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import QPainleve.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Linear equations for carrying flag steps into one another

The equations restrict each evaluated map to a source step and project to
the quotient by the target step. Different steps can live in different
fibres, and no ordering of the steps is required.
-/

public noncomputable section

open scoped TensorProduct

namespace LinearMap

variable {ι : Type*} {M : Type*} {E F : ι → Type*} [AddCommGroup M]
  [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)]

section

variable {R : Type*} [CommRing R] [Module R M] [∀ i, Module R (E i)] [∀ i, Module R (F i)]
  (ev : ∀ i, M →ₗ[R] (E i →ₗ[R] F i)) (P : ∀ i, Submodule R (E i)) (Q : ∀ i, Submodule R (F i))

/-- The linear equations for a parameter to carry each step of a flag
into the corresponding target step. -/
def flagEquations : M →ₗ[R] ∀ i, (P i →ₗ[R] F i ⧸ Q i) :=
  pi fun i ↦ ((ev i).compl₂ (P i).subtype).compr₂ (Q i).mkQ

@[simp]
theorem flagEquations_apply (x : M) (i : ι) :
    flagEquations ev P Q x i = (Q i).mkQ ∘ₗ (ev i x ∘ₗ (P i).subtype) := by rfl

/-- The flag equations cut out precisely the parameters satisfying the inclusions. -/
theorem mem_ker_flagEquations_iff {x : M} :
    x ∈ ker (flagEquations ev P Q) ↔ ∀ i, (P i).map (ev i x) ≤ Q i := by
  rw [mem_ker, funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.zero_apply, flagEquations_apply, ← range_le_ker_iff, range_comp,
    Submodule.range_subtype, Submodule.ker_mkQ]

/-- For a finite family of finite projective source steps, the same equations
after arbitrary base change cut out the flag inclusions on the new fibres. -/
theorem ker_baseChange_flagEquations [Finite ι] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)] (S : Type*) [CommRing S] [Algebra R S] :
    ker ((flagEquations ev P Q).baseChange S) =
      ker (flagEquations
        (fun i ↦ ((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S)
        (fun i ↦ (P i).baseChange S) (fun i ↦ (Q i).baseChange S)) := by
  ext x
  rw [mem_ker_flagEquations_iff]
  let e := TensorProduct.piRightBaseChange R S (fun i ↦ P i →ₗ[R] F i ⧸ Q i)
  rw [mem_ker, ← e.map_eq_zero_iff, funext_iff]
  apply forall_congr'
  intro i
  have h := isBaseChange_baseChangeHom R S (P i) (F i ⧸ Q i)
  have he : h.equiv (e ((flagEquations ev P Q).baseChange S x) i) =
      (Q i).mkQ.baseChange S ∘ₗ
        ((((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ∘ₗ
          (P i).subtype.baseChange S) := by
    induction x with
    | tmul s y =>
      simp only [e, baseChange_tmul, TensorProduct.piRightBaseChange_tmul, h.equiv_tmul,
        baseChangeHom_apply, flagEquations_apply, baseChange_comp, liftBaseChange_tmul,
        comp_apply, smul_comp, comp_smul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy, comp_add, add_comp]
  rw [Pi.zero_apply, ← h.equiv.map_eq_zero_iff, he, ← range_le_ker_iff, range_comp,
    range_baseChange, Submodule.range_subtype, ker_baseChange_of_surjective S _
      (Q i).mkQ_surjective, Submodule.ker_mkQ]

end

variable {K : Type*} [Field K] [Module K M] [∀ i, Module K (E i)] [∀ i, Module K (F i)]
  {ev : ∀ i, M →ₗ[K] (E i →ₗ[K] F i)} {P : ∀ i, Submodule K (E i)}
  {Q : ∀ i, Submodule K (F i)} [∀ i, FiniteDimensional K (Q i)]

/-- If the evaluations are injective on the source steps and the target steps
have no larger dimension, the flag equations already express equality of steps. -/
theorem mem_ker_flagEquations_iff_map_eq {x : M}
    (hinj : ∀ i, Function.Injective ((ev i x).domRestrict (P i)))
    (hdim : ∀ i, Module.finrank K (Q i) ≤ Module.finrank K (P i)) :
    x ∈ ker (flagEquations ev P Q) ↔ ∀ i, (P i).map (ev i x) = Q i := by
  rw [mem_ker_flagEquations_iff]
  refine ⟨fun h i ↦ Submodule.eq_of_le_of_finrank_le (h i) ?_, fun h i ↦ (h i).le⟩
  rw [← range_domRestrict, ← (LinearEquiv.ofInjective _ (hinj i)).finrank_eq]
  exact hdim i

end LinearMap
