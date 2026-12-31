/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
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

/-- Express the bundled inclusion equations as a product of maps for rewriting
under operations such as `LinearMap.prod` and `LinearMap.baseChange`. -/
theorem submoduleInclusionEquations_def :
    submoduleInclusionEquations ev P Q =
      LinearMap.pi fun i ↦ ((ev i).compl₂ (P i).subtype).compr₂ (Q i).mkQ := by rfl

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

variable {S : Type*}

section
variable [CommSemiring S] [Algebra R S]

/-- After comparison with the product and Hom spaces, each extended equation restricts
the extended evaluation to the source and projects to the extended quotient. -/
@[simp] theorem liftBaseChange_piRightHom_baseChange_submoduleInclusionEquations
    (x : S ⊗[R] M) (i : ι) :
    (baseChangeHom R S (P i) (F i ⧸ Q i)).liftBaseChange S
      (TensorProduct.piRightHom R S S (fun j ↦ P j →ₗ[R] F j ⧸ Q j)
        ((submoduleInclusionEquations ev P Q).baseChange S x) i) =
      (Q i).mkQ.baseChange S ∘ₗ
        (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x ∘ₗ
          (P i).subtype.baseChange S) := by
  let f := LinearMap.proj i ∘ₗ submoduleInclusionEquations ev P Q
  let g := (baseChangeHom R S (E i) (F i)) ∘ₗ ev i
  let b := baseChangeHom R S (P i) (F i ⧸ Q i)
  let t := LinearMap.compRight S ((Q i).mkQ.baseChange S) ∘ₗ
    LinearMap.lcomp S (S ⊗[R] F i) ((P i).subtype.baseChange S)
  have comm : b.comp f = (t.restrictScalars R).comp g := by
    apply LinearMap.ext
    intro y
    change (submoduleInclusionEquations ev P Q y i).baseChange S = _
    rw [submoduleInclusionEquations_apply, baseChange_comp, baseChange_comp]
    rfl
  rw [TensorProduct.piRightHom_apply_eq_lTensor_proj]
  change b.liftBaseChange S ((LinearMap.proj i).baseChange S
    ((submoduleInclusionEquations ev P Q).baseChange S x)) = _
  rw [← comp_apply _ _ x, ← baseChange_comp]
  change b.liftBaseChange S (f.baseChange S x) = _
  rw [← comp_apply, liftBaseChange_comp_baseChange S comm, comp_apply]
  rfl

end

variable [CommRing S] [Algebra R S]

private theorem inclusion_iff (x : S ⊗[R] M) (i : ι) :
    ((P i).baseChange S).map
        (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ≤ (Q i).baseChange S ↔
      (baseChangeHom R S (P i) (F i ⧸ Q i)).liftBaseChange S
        (TensorProduct.piRightHom R S S (fun j ↦ P j →ₗ[R] F j ⧸ Q j)
          ((submoduleInclusionEquations ev P Q).baseChange S x) i) = 0 := by
  rw [liftBaseChange_piRightHom_baseChange_submoduleInclusionEquations,
    ← range_le_ker_iff, range_comp, range_baseChange, Submodule.range_subtype,
    ker_baseChange_of_surjective S _ (Q i).mkQ_surjective, Submodule.ker_mkQ]

/-- Vanishing of the extended equations implies each inclusion over the new algebra. -/
theorem map_le_of_baseChange_submoduleInclusionEquations_eq_zero {x : S ⊗[R] M}
    (h : (submoduleInclusionEquations ev P Q).baseChange S x = 0) (i : ι) :
    ((P i).baseChange S).map
      (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ≤ (Q i).baseChange S := by
  rw [inclusion_iff, h, map_zero, Pi.zero_apply, map_zero]

/-- Extended equations detect inclusions whenever the product and Hom comparisons are injective. -/
theorem baseChange_submoduleInclusionEquations_eq_zero_iff_of_injective
    (hpi : Function.Injective (TensorProduct.piRightHom R S S (fun i ↦ P i →ₗ[R] F i ⧸ Q i)))
    (hinj : ∀ i, Function.Injective ((baseChangeHom R S (P i) (F i ⧸ Q i)).liftBaseChange S))
    (x : S ⊗[R] M) :
    (submoduleInclusionEquations ev P Q).baseChange S x = 0 ↔
      ∀ i, ((P i).baseChange S).map
        (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ≤ (Q i).baseChange S := by
  refine ⟨map_le_of_baseChange_submoduleInclusionEquations_eq_zero ev P Q, fun h ↦ ?_⟩
  apply hpi
  rw [map_zero]
  funext i
  rw [Pi.zero_apply, ← (hinj i).eq_iff, map_zero, ← inclusion_iff]
  exact h i

/-- For a finite family of finite projective sources the vanishing test works over every algebra. -/
@[simp] theorem baseChange_submoduleInclusionEquations_eq_zero_iff
    [Finite ι] [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)] (x : S ⊗[R] M) :
    (submoduleInclusionEquations ev P Q).baseChange S x = 0 ↔
      ∀ i, ((P i).baseChange S).map
        (((baseChangeHom R S (E i) (F i)) ∘ₗ ev i).liftBaseChange S x) ≤ (Q i).baseChange S := by
  apply baseChange_submoduleInclusionEquations_eq_zero_iff_of_injective
  · classical
    let := Fintype.ofFinite ι
    exact (TensorProduct.piRight R S S (fun i ↦ P i →ₗ[R] F i ⧸ Q i)).injective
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
  rw [← range_domRestrict, LinearMap.finrank_range_of_inj (hinj i)]
  exact hdim i

end QPainleve
