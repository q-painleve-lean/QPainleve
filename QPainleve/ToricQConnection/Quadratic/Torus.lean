/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Point
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic

/-!
# The quadratic point cokernel on the whole two-dimensional torus

The quotient of the Laurent ring by the projected image is the base ring,
with quotient map given by evaluation at the original point.
-/

public noncomputable section

open Polynomial Matrix TauCeti
open scoped Matrix

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R : Type*} [CommRing R] (P : Data R) (t : R[X])

local notation "T" => LaurentRing R (Fin 2)

/-- The last row of the Laurent presentation after deleting the first row. -/
def projected : (Fin 2 → T) →ₗ[T] T :=
  LinearMap.proj 1 ∘ₗ
    (1 - (LaurentRing.X 1 : T) •
      ((aeval (R := R) (LaurentRing.X 0 : T)) : R[X] →+* T).mapMatrix (P.modified t)).mulVecLin

/-- Expansion of the Laurent presentation. -/
theorem projected_def :
    P.projected t = LinearMap.proj 1 ∘ₗ
      (1 - (LaurentRing.X 1 : T) •
        ((aeval (R := R) (LaurentRing.X 0 : T)) : R[X] →+* T).mapMatrix (P.modified t)).mulVecLin :=
  by rfl

variable (hξ : IsUnit P.ξ)

/-- The projected image cuts out the original point scheme-theoretically. -/
theorem range_projected :
    LinearMap.range (P.projected t) =
      RingHom.ker (LaurentRing.aeval (R := R) ![hξ.unit, P.w⁻¹] : T →+* R) := by
  rw [projected_def, ← LaurentRing.val_unitX (R := R) (1 : Fin 2)]
  apply P.range_last_row_eq_ker
  · intro U _ _ f g h
    apply LaurentRing.algHom_ext
    intro i
    fin_cases i
    · exact h _ (Set.mem_insert _ _)
    · exact h _ (by simp)
  · simp
  · simp

/-- The cokernel is the base ring with Laurent action through point evaluation. -/
def cokernelEquiv :
    (T ⧸ (LinearMap.range (P.projected t) : Ideal T)) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (P.range_projected t hξ)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (LaurentRing.aeval_surjective ![hξ.unit, P.w⁻¹]))

/-- On representatives the equivalence is evaluation at the recovered point. -/
@[simp] theorem cokernelEquiv_mk (f : T) :
    P.cokernelEquiv t hξ (Ideal.Quotient.mk _ f) =
      LaurentRing.aeval (R := R) ![hξ.unit, P.w⁻¹] f := by
  rw [cokernelEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The inverse sends scalars to their constant Laurent representatives. -/
@[simp] theorem cokernelEquiv_symm_apply (r : R) :
    (P.cokernelEquiv t hξ).symm r = Ideal.Quotient.mk _ (algebraMap R T r) := by
  apply (P.cokernelEquiv t hξ).injective
  rw [AlgEquiv.apply_symm_apply, cokernelEquiv_mk, AlgHom.commutes]
  rfl

end QPainleve.ToricQConnection.Quadratic.Data
