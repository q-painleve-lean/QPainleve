/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Point
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
import TauCeti.RingTheory.Ideal.Quotient.KerEquiv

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
  let x := LaurentRing.X 0 - algebraMap R T P.ξ
  let y := LaurentRing.X 1
  let b := algebraMap R T (P.w : R) - algebraMap R T P.correction * x
  (-y * x) • LinearMap.proj 0 + (1 - y * b) • LinearMap.proj 1

/-- Expansion of the Laurent presentation. -/
theorem projected_def :
    P.projected = LinearMap.proj 1 ∘ₗ
      (1 - (LaurentRing.X 1 : T) •
        ((aeval (R := R) (LaurentRing.X 0 : T)) : R[X] →+* T).mapMatrix (P.modified t)).mulVecLin :=
  by
    apply LinearMap.ext
    intro z
    simp [projected, modified_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
    ring

/-- The projected image gives the point ideal for arbitrary first coordinate. -/
theorem range_projected_eq_span :
    LinearMap.range P.projected =
      Ideal.span {LaurentRing.X 0 - algebraMap R T P.ξ,
        1 - LaurentRing.X 1 * algebraMap R T (P.w : R)} := by
  rw [P.projected_def 0, ← LaurentRing.val_unitX (R := R) (1 : Fin 2)]
  simpa using P.range_last_row 0
    ((aeval (R := R) (LaurentRing.X 0 : T)) : R[X] →+* T) (LaurentRing.unitX 1)

variable (hξ : IsUnit P.ξ)

/-- The projected image cuts out the original point scheme-theoretically. -/
theorem range_projected :
    LinearMap.range P.projected =
      RingHom.ker (LaurentRing.aeval (R := R) ![hξ.unit, P.w⁻¹] : T →+* R) := by
  rw [P.projected_def 0, ← LaurentRing.val_unitX (R := R) (1 : Fin 2)]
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
    (T ⧸ (LinearMap.range P.projected : Ideal T)) ≃ₐ[R] R :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq (LaurentRing.aeval_surjective ![hξ.unit, P.w⁻¹])
    (P.range_projected hξ).symm

/-- On representatives the equivalence is evaluation at the recovered point. -/
@[simp] theorem cokernelEquiv_mk (f : T) :
    P.cokernelEquiv hξ (Ideal.Quotient.mk _ f) =
      LaurentRing.aeval (R := R) ![hξ.unit, P.w⁻¹] f := by
  exact TauCeti.Ideal.quotientAlgEquivOfKerEq_mk _ _ f

/-- The inverse sends scalars to their constant Laurent representatives. -/
@[simp] theorem cokernelEquiv_symm_apply (r : R) :
    (P.cokernelEquiv hξ).symm r = Ideal.Quotient.mk _ (algebraMap R T r) := by
  have h := TauCeti.Ideal.quotientAlgEquivOfKerEq_symm_apply
    (LaurentRing.aeval_surjective ![hξ.unit, P.w⁻¹]) (P.range_projected hξ).symm (algebraMap R T r)
  rw [AlgHom.commutes] at h
  exact h

end QPainleve.ToricQConnection.Quadratic.Data
