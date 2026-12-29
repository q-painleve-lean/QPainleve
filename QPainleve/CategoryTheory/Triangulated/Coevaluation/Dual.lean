/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Coefficient
public import QPainleve.CategoryTheory.Linear.Coevaluation.Pairing
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift

/-!
# The dual coefficients of coevaluation

In the additive closure of the shifts of E, morphisms out of E compute
the dual of morphisms to E. A coevaluation triangle therefore computes
the dual Hom modules of its middle term, with no choice of bases.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

namespace ObjectProperty

variable {R : Type*} [CommSemiring R] [Linear R C] {E : C}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Bijective (algebraMap R (End E)))

include ho in
/-- Duality on the summands of finite sums of shifts. -/
theorem triangEnvelopeIter_zero_le_homDuality :
    (singleton E).triangEnvelopeIter 0 ≤ Linear.homDuality hEnd := by
  rw [triangEnvelopeIter_zero, retractClosure_le_iff]
  apply limitsClosure_le
  rintro X ⟨_, n, e, ⟨⟩⟩
  apply (Linear.homDuality hEnd).prop_of_iso e.symm
  by_cases hn : n = 0
  · subst n
    exact (Linear.homDuality hEnd).prop_of_iso ((shiftFunctorZero C ℤ).app E).symm
      (Linear.homDuality_self hEnd)
  have := ho n hn
  have : Subsingleton (E⟦n⟧ ⟶ E) := by
    let i := (shiftFunctorZero C ℤ).app E
    have := homOrthogonal_shifts ho hn
    exact (i.symm.homToEquiv (Z := E⟦n⟧)).injective.subsingleton
  apply (Linear.homDuality_iff hEnd _).mpr
  exact Function.bijective_of_subsingleton' (TauCeti.homPairingOfBijective hEnd (E⟦n⟧))

variable {T U : Triangle C}
    (hT : T ∈ distTriang _) (hB : (singleton E).triangEnvelope.leftOrthogonal T.obj₁)
    (hY : (singleton E).triangEnvelopeIter 0 T.obj₃)
    (d : ℤ) [(shiftFunctor C d).Linear R]

/-- At degree d the coefficient of E is the dual of Hom from the original
object into E[d]. -/
def coefficientDualEquiv :
    (E ⟶ T.obj₃⟦-d⟧) ≃ₗ[R] Module.Dual R (T.obj₂ ⟶ E⟦d⟧) :=
  (LinearEquiv.ofBijective (TauCeti.homPairingOfBijective hEnd _)
    ((Linear.homDuality_iff hEnd _).mp (triangEnvelopeIter_zero_le_homDuality ho hEnd _
      (((singleton E).triangEnvelopeIter 0).le_shift (-d) _ hY)))).trans
        (coefficientHomEquiv R hT hB ((singleton E).le_triangEnvelope E (by simp)) d).symm.dualMap

/-- Pairing a coefficient with the class induced by a map back to E
recovers the scalar of their composite. -/
theorem coefficientDualEquiv_apply_coefficientHomEquiv (a : E ⟶ T.obj₃⟦-d⟧)
    (b : T.obj₃⟦-d⟧ ⟶ E) :
    coefficientDualEquiv ho hEnd hT hB hY d a
      (coefficientHomEquiv R hT hB ((singleton E).le_triangEnvelope E (by simp)) d b) =
        TauCeti.homPairingOfBijective hEnd _ a b := by
  simp only [coefficientDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Covariance of the dual coefficient in a map of coevaluation triangles. -/
theorem coefficientDualEquiv_naturality (hU : U ∈ distTriang _)
    (hA : (singleton E).triangEnvelope.leftOrthogonal U.obj₁)
    (hZ : (singleton E).triangEnvelopeIter 0 U.obj₃)
    (f : T ⟶ U) (a : E ⟶ T.obj₃⟦-d⟧) (b : U.obj₂ ⟶ E⟦d⟧) :
    coefficientDualEquiv ho hEnd hU hA hZ d (a ≫ f.hom₃⟦-d⟧') b =
      coefficientDualEquiv ho hEnd hT hB hY d a (f.hom₂ ≫ b) := by
  have hE := (singleton E).le_triangEnvelope E (by simp)
  obtain ⟨g, rfl⟩ := (coefficientHomEquiv R hU hA hE d).surjective b
  rw [← coefficientHomEquiv_naturality R hT hB hE d hU hA f,
    coefficientDualEquiv_apply_coefficientHomEquiv, coefficientDualEquiv_apply_coefficientHomEquiv,
    TauCeti.homPairingOfBijective_comp]

end ObjectProperty

end CategoryTheory
