/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Basic
public import QPainleve.Algebra.QuantumTorus.Intertwiner.Basic

/-!
# Laurent shifts and quantum torus operators

Fixing the Laurent module fixes the coordinate operator. The remaining
datum is precisely a bijective semilinear shift. On morphisms, the
intertwining equations recover Laurent linearity and horizontality.
-/

public noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial TauCeti LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.Operators

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {q : Rˣ}
    {f : M →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] M} (hf : Function.Bijective f)
    [AddCommMonoid N] [Module R N]

/-- Testing the coordinate generator suffices for linearity through an arbitrary
Laurent specialization, and the other generator tests horizontality. -/
theorem mem_intertwiners_iff_of_laurent_X
    {S : Type*} [Semiring S] [Algebra R S] [Module S N] [IsScalarTower R S N]
    (A : Operators q (Module.End R M)) (B : Operators q (Module.End R N))
    (φ : R[T;T⁻¹] →ₐ[R] S)
    (hA : ∀ x, A.X.val x = (T 1 : R[T;T⁻¹]) • x)
    (hB : ∀ y, B.X.val y = φ (T 1) • y) (u : M →ₗ[R] N) :
    u ∈ A.intertwiners B ↔
      (∀ a : R[T;T⁻¹], ∀ x, u (a • x) = φ a • u x) ∧ Function.Semiconj u A.F.val B.F.val := by
  rw [mem_intertwiners_iff, and_comm]
  simp only [Function.Semiconj, hA, hB]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ u.map_smul_of_map_T_one_smul φ h, fun h ↦ h (T 1)⟩

variable [Module R[T;T⁻¹] N] [IsScalarTower R R[T;T⁻¹] N]
    {g : N →ₛₗ[(rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] N} (hg : Function.Bijective g)

/-- An intertwiner is exactly a horizontal map linear over Laurent polynomials. -/
theorem mem_intertwiners_ofLaurentShift_iff (u : M →ₗ[R] N) :
    u ∈ (ofLaurentShift hf).intertwiners (ofLaurentShift hg) ↔
      (∀ a : R[T;T⁻¹], ∀ x, u (a • x) = a • u x) ∧ Function.Semiconj u f g := by
  rw [(ofLaurentShift hf).mem_intertwiners_iff_of_laurent_X (ofLaurentShift hg) (AlgHom.id _ _)
    (fun x ↦ by rw [ofLaurentShift_X]; rfl)
    (fun y ↦ by rw [ofLaurentShift_X]; rfl)]
  simp only [Function.Semiconj, ofLaurentShift_F_apply, AlgHom.id_apply]

end QPainleve.IntegralTorus.Operators
