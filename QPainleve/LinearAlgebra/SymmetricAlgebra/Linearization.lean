/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.Algebra.Algebra.Tower

/-!
# Linearization at a point of a symmetric algebra

An algebra equivalence between symmetric algebras identifies the generating
modules. It need not preserve the augmentation or the grading. For the inverse
linearization the point must be transported by the original equivalence.
-/

public noncomputable section

namespace SymmetricAlgebra

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The differential at a point, expressed in the generating module. -/
def differentialAt (x : SymmetricAlgebra R M →ₐ[R] R) : SymmetricAlgebra R M →ₗ[R] M :=
  letI := Module.compHom M x.toRingHom
  letI := x.isScalarTower_compHom (M := M)
  (mkDerivation (LinearMap.id : M →ₗ[R] M)).toLinearMap

variable (x : SymmetricAlgebra R M →ₐ[R] R)

@[simp] theorem differentialAt_ι (m : M) : differentialAt x (ι R M m) = m := by
  simp [differentialAt]

@[simp] theorem differentialAt_algebraMap (r : R) :
    differentialAt x (algebraMap R (SymmetricAlgebra R M) r) = 0 := by
  simp [differentialAt]

@[simp] theorem differentialAt_one : differentialAt x 1 = 0 := by
  simpa using differentialAt_algebraMap x 1

theorem differentialAt_mul (a b : SymmetricAlgebra R M) :
    differentialAt x (a * b) = x a • differentialAt x b + x b • differentialAt x a := by
  let := Module.compHom M x.toRingHom
  let := x.isScalarTower_compHom (M := M)
  exact (mkDerivation (LinearMap.id : M →ₗ[R] M)).leibniz a b

/-- The map on cotangent spaces induced by a substitution at a point. -/
def linearization (f : SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R M) : N →ₗ[R] M :=
  differentialAt x ∘ₗ f.toLinearMap ∘ₗ ι R N

theorem linearization_apply (f : SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R M) (n : N) :
    linearization x f n = differentialAt x (f (ι R N n)) := by rfl

/-- Chain rule for evaluating the differential of a substituted polynomial. -/
theorem differentialAt_algHom_apply (f : SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R M)
    (a : SymmetricAlgebra R N) :
    differentialAt x (f a) = linearization x f (differentialAt (x.comp f) a) := by
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι n => simp [linearization_apply]
  | mul a b ha hb => simp [differentialAt_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

@[simp] theorem linearization_id :
    linearization x (AlgHom.id R _) = LinearMap.id := by
  ext
  simp [linearization_apply]

@[simp] theorem linearization_map (f : N →ₗ[R] M) :
    linearization x (map R f) = f := by
  ext
  simp [linearization_apply]

/-- The second factor is linearized at the image of the point. -/
theorem linearization_comp (f : SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R M)
    (g : SymmetricAlgebra R P →ₐ[R] SymmetricAlgebra R N) :
    linearization x (f.comp g) = linearization x f ∘ₗ linearization (x.comp f) g := by
  ext p
  exact differentialAt_algHom_apply x f (g (ι R P p))

/-- Recover a linear equivalence of the generating modules from an arbitrary
algebra equivalence, using any point of the target. -/
def linearizationEquiv (e : SymmetricAlgebra R N ≃ₐ[R] SymmetricAlgebra R M) : N ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (linearization x e.toAlgHom)
    (linearization (x.comp e.toAlgHom) e.symm.toAlgHom)
    (by rw [← linearization_comp, AlgEquiv.comp_symm, linearization_id])
    (by
      have h := linearization_comp (x.comp e.toAlgHom) e.symm.toAlgHom e.toAlgHom
      rw [AlgEquiv.symm_comp, linearization_id, AlgHom.comp_assoc, AlgEquiv.comp_symm,
        AlgHom.comp_id] at h
      exact h.symm)

@[simp] theorem linearizationEquiv_apply (e : SymmetricAlgebra R N ≃ₐ[R] SymmetricAlgebra R M)
    (n : N) : linearizationEquiv x e n = linearization x e.toAlgHom n := by rfl

@[simp] theorem linearizationEquiv_symm_apply (e : SymmetricAlgebra R N ≃ₐ[R] SymmetricAlgebra R M)
    (m : M) : (linearizationEquiv x e).symm m =
      linearization (x.comp e.toAlgHom) e.symm.toAlgHom m := by rfl

/-- The ungraded symmetric algebra determines the generating module up to
linear equivalence, including for modules which are not projective. -/
theorem nonempty_algEquiv_iff :
    Nonempty (SymmetricAlgebra R N ≃ₐ[R] SymmetricAlgebra R M) ↔ Nonempty (N ≃ₗ[R] M) :=
  ⟨Nonempty.map (linearizationEquiv algebraMapInv), Nonempty.map (mapEquiv R)⟩

end SymmetricAlgebra
