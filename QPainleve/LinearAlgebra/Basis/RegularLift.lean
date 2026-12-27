/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Regular.Basis
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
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
  subst I
  have := (Module.free_quotSMulTop_iff_free_of_isHausdorff S M
    (hj (Ideal.mem_span_singleton_self x)) hx).mp
      (.of_basis (b.map (QuotSMulTop.quotSpanSingletonSMulTopEquiv x M)))
  exact ⟨liftOfLeJacobson hj b v hv, liftOfLeJacobson_apply hj b v hv⟩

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
