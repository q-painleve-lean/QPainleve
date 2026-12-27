/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Lifting a specified basis across a regular equation
-/

public section

open Submodule

namespace Module.Basis

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {I : Ideal S} {x : S}

/-- Over a separated ring, every family lifting a basis modulo a regular
element of the Jacobson radical is a basis of a finite module. -/
theorem exists_basis_of_regular_lift [Module.Finite S M] [IsHausdorff I S]
    (b : Basis ι (S ⧸ I) (M ⧸ (I • ⊤ : Submodule S M))) (v : ι → M)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) (hI : I = Ideal.span {x})
    (hx : IsSMulRegular M x) (hj : I ≤ Ring.jacobson S) :
    ∃ B : Basis ι S M, ∀ i, B i = v i := by
  have hspan : ⊤ ≤ span S (Set.range v) := by
    apply Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson Module.Finite.fg_top hj
    have hc : (I • (⊤ : Submodule S M)).mkQ ∘ v = b := funext hv
    rw [Submodule.map_mkQ_span_eq_restrictScalars_span, ← Set.range_comp, hc, b.span_eq]
    exact le_top
  exact ⟨Basis.mk (b.linearIndependent_lift v hv hI hx) hspan, fun _ ↦ Basis.mk_apply ..⟩

/-- A basis over the coefficient ring of a section may be lifted through
the same quotient viewed over the ambient ring. -/
theorem exists_basis_of_regular_section [Module.Finite S M] [IsHausdorff I S]
    (e : R ≃ₐ[R] S ⧸ I) {P : Submodule R M}
    (hp : P = (I • (⊤ : Submodule S M)).restrictScalars R)
    (b : Basis ι R (M ⧸ P)) (v : ι → M) (hv : ∀ i, P.mkQ (v i) = b i)
    (hI : I = Ideal.span {x}) (hx : IsSMulRegular M x) (hj : I ≤ Ring.jacobson S) :
    ∃ B : Basis ι S M, ∀ i, B i = v i := by
  subst P
  let c := b.map (Submodule.Quotient.restrictScalarsEquiv R _)
  have he (r : R) (y : M ⧸ (I • (⊤ : Submodule S M))) :
      e.toRingEquiv r • y = r • y := by
    have h : e.toRingEquiv r = algebraMap R (S ⧸ I) r := e.commutes r
    rw [h, IsScalarTower.algebraMap_apply R S (S ⧸ I), algebraMap_smul, algebraMap_smul]
  apply exists_basis_of_regular_lift (c.mapCoeffs e.toRingEquiv he) v _ hI hx hj
  intro i
  simp [c, ← hv]

end Module.Basis
