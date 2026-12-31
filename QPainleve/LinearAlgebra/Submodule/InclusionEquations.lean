/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Submodule inclusion equations

Each equation restricts an evaluated map to a source submodule and projects
to the quotient by the target submodule. The ambient modules may vary with
the index, and the family need not be ordered.
-/

public noncomputable section

open scoped TensorProduct

open LinearMap

namespace QPainleve

variable {ι : Type*} {M : Type*} {E F : ι → Type*} [∀ i, AddCommGroup (F i)]

section

variable [AddCommMonoid M] [∀ i, AddCommMonoid (E i)]
variable {R : Type*} [CommRing R] [Module R M] [∀ i, Module R (E i)] [∀ i, Module R (F i)]
  (ev : ∀ i, M →ₗ[R] (E i →ₗ[R] F i)) (P : ∀ i, Submodule R (E i)) (Q : ∀ i, Submodule R (F i))

/-- Linear equations for a parameter to carry each source submodule
into the corresponding target submodule. -/
def submoduleInclusionEquations : M →ₗ[R] ∀ i, (P i →ₗ[R] F i ⧸ Q i) :=
  pi fun i ↦ ((ev i).compl₂ (P i).subtype).compr₂ (Q i).mkQ

@[simp]
theorem submoduleInclusionEquations_apply (x : M) (i : ι) :
    submoduleInclusionEquations ev P Q x i = (Q i).mkQ ∘ₗ (ev i x ∘ₗ (P i).subtype) := by rfl

/-- The inclusion equations cut out precisely the parameters satisfying the inclusions. -/
@[simp] theorem submoduleInclusionEquations_eq_zero_iff (x : M) :
    submoduleInclusionEquations ev P Q x = 0 ↔ ∀ i, (P i).map (ev i x) ≤ Q i := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.zero_apply, submoduleInclusionEquations_apply, ← range_le_ker_iff, range_comp,
    Submodule.range_subtype, Submodule.ker_mkQ]

/-- The kernel is the intersection of the inverse images of the compatible maps. -/
theorem ker_submoduleInclusionEquations :
    ker (submoduleInclusionEquations ev P Q) = ⨅ i, ((P i).compatibleMaps (Q i)).comap (ev i) := by
  ext x
  simp only [mem_ker, submoduleInclusionEquations_eq_zero_iff, Submodule.mem_iInf,
    Submodule.mem_comap, Submodule.mem_compatibleMaps, Submodule.map_le_iff_le_comap]

variable [Finite ι] {S : Type*} [CommRing S] [Algebra R S]

/-- Extended equations detect inclusions whenever the comparison maps on Hom are injective. -/
theorem baseChange_submoduleInclusionEquations_eq_zero_iff_of_injective
    (hinj : ∀ i, Function.Injective ((baseChangeHom R S (P i) (F i ⧸ Q i)).liftBaseChange S))
    (x : S ⊗[R] M) :
    (submoduleInclusionEquations ev P Q).baseChange S x = 0 ↔
      ∀ i, ((P i).baseChange S).map
        (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ≤ (Q i).baseChange S := by
  let f := fun i ↦ ((ev i).compl₂ (P i).subtype).compr₂ (Q i).mkQ
  have hpi : (submoduleInclusionEquations ev P Q).baseChange S x = 0 ↔
      ∀ i, (f i).baseChange S x = 0 := by
    simpa only [submoduleInclusionEquations, baseChange_eq_lTensor, Pi.zero_apply,
      TensorProduct.tmul_zero] using TensorProduct.lTensor_pi_eq_tmul_iff f x 1 0
  rw [hpi]
  apply forall_congr'
  intro i
  let g := (baseChangeHom R S (E i) (F i)) ∘ₗ ev i
  let b := baseChangeHom R S (P i) (F i ⧸ Q i)
  let t := ((LinearMap.id (M := S ⊗[R] E i →ₗ[S] S ⊗[R] F i) (R := S)).compl₂
    ((P i).subtype.baseChange S)).compr₂ ((Q i).mkQ.baseChange S)
  have comm : b.comp (f i) = (t.restrictScalars R).comp g := by
    apply LinearMap.ext
    intro y
    change ((Q i).mkQ ∘ₗ (ev i y ∘ₗ (P i).subtype)).baseChange S = _
    rw [baseChange_comp, baseChange_comp]
    rfl
  rw [← (hinj i).eq_iff, map_zero, ← comp_apply,
    liftBaseChange_comp_baseChange S comm, comp_apply]
  change ((Q i).mkQ.baseChange S ∘ₗ (g.liftBaseChange S x ∘ₗ (P i).subtype.baseChange S)) = 0 ↔ _
  rw [← range_le_ker_iff, range_comp, range_baseChange, Submodule.range_subtype,
    ker_baseChange_of_surjective S _ (Q i).mkQ_surjective, Submodule.ker_mkQ]

/-- For finite projective source submodules the vanishing test works over every algebra. -/
@[simp] theorem baseChange_submoduleInclusionEquations_eq_zero_iff
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)] (x : S ⊗[R] M) :
    (submoduleInclusionEquations ev P Q).baseChange S x = 0 ↔
      ∀ i, ((P i).baseChange S).map
        (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ≤ (Q i).baseChange S := by
  apply baseChange_submoduleInclusionEquations_eq_zero_iff_of_injective
  intro i
  exact (isBaseChange_baseChangeHom R S (P i) (F i ⧸ Q i)).equiv.injective

end

variable [AddCommMonoid M] [∀ i, AddCommGroup (E i)]
variable {K : Type*} [Field K] [Module K M] [∀ i, Module K (E i)] [∀ i, Module K (F i)]
  {ev : ∀ i, M →ₗ[K] (E i →ₗ[K] F i)} {P : ∀ i, Submodule K (E i)}
  {Q : ∀ i, Submodule K (F i)} [∀ i, FiniteDimensional K (Q i)]

/-- If the evaluations are injective on the source submodules and the target submodules
have no larger dimension, the inclusions are equalities. -/
theorem submoduleInclusionEquations_eq_zero_iff_map_eq {x : M}
    (hinj : ∀ i, Function.Injective ((ev i x).domRestrict (P i)))
    (hdim : ∀ i, Module.finrank K (Q i) ≤ Module.finrank K (P i)) :
    submoduleInclusionEquations ev P Q x = 0 ↔ ∀ i, (P i).map (ev i x) = Q i := by
  rw [submoduleInclusionEquations_eq_zero_iff]
  refine ⟨fun h i ↦ Submodule.eq_of_le_of_finrank_le (h i) ?_, fun h i ↦ (h i).le⟩
  rw [← range_domRestrict, ← (LinearEquiv.ofInjective _ (hinj i)).finrank_eq]
  exact hdim i

end QPainleve
