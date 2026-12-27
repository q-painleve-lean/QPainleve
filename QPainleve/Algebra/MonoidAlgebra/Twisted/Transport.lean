/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.Graded
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic

/-!
# Transport on products of grades

Product translations form a projective representation. Compatible fiber maps
intertwine the induced twisted algebra action on the full product of grades.
-/

public noncomputable section

namespace QPainleve.GradedTranslations

open TauCeti Multiplicative

variable {G I R : Type*} [AddGroup G] [AddGroup I] [CommSemiring R] {d : G →+ I}
  {α : Multiplicative G → Multiplicative G → Rˣ}
  [IsFactorSet α] {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  (A : GradedTranslations d (fun g h ↦ α (ofAdd g) (ofAdd h)) V)

/-- Product translations form a projective representation with the same
factor set as the translations of the individual grades. -/
theorem isProjectiveRep_productShift :
    IsProjectiveRep (fun g : Multiplicative G ↦ A.productShift g.toAdd) α where
  isFactorSet := inferInstance
  map_one := A.productShift_zero
  mul_apply g h := A.productShift_add g.toAdd h.toAdd

/-- The twisted monoid algebra acts by translations on the full product of grades. -/
def productAction : twistedMonoidAlgebra R (Multiplicative G) α →ₐ[R] Module.End R (∀ i, V i) :=
  A.isProjectiveRep_productShift.toAlgHom

@[simp] theorem productAction_of (g : Multiplicative G) :
    A.productAction (TwistedMonoidAlgebra.of g) = (A.productShift g.toAdd).toLinearMap :=
  A.isProjectiveRep_productShift.toAlgHom_of g

/-- A compatible family of linear maps intertwines every algebra element,
including arbitrary finite linear combinations of characters. -/
theorem Compatible.semiconj_productAction
    {A : GradedTranslations d (fun g h ↦ α (ofAdd g) (ofAdd h)) V}
    {B : GradedTranslations d (fun g h ↦ α (ofAdd g) (ofAdd h)) W}
    {e : ∀ i, V i →ₗ[R] W i} (he : A.Compatible B e)
    (z : twistedMonoidAlgebra R (Multiplicative G) α) :
    Function.Semiconj (LinearMap.piMap e) (A.productAction z) (B.productAction z) := by
  intro x
  let E := LinearMap.piMap e
  let L : twistedMonoidAlgebra R (Multiplicative G) α →ₗ[R] (∀ i, W i) :=
    E.comp (A.productAction.toLinearMap.flip x)
  let K : twistedMonoidAlgebra R (Multiplicative G) α →ₗ[R] (∀ i, W i) :=
    B.productAction.toLinearMap.flip (E x)
  have hh : L = K := by
    apply (TwistedMonoidAlgebra.basis R _ α).ext
    intro g
    rw [TwistedMonoidAlgebra.basis_apply]
    change E (A.productAction (TwistedMonoidAlgebra.of g) x) =
      B.productAction (TwistedMonoidAlgebra.of g) (E x)
    rw [productAction_of, productAction_of]
    exact he.semiconj g.toAdd x
  exact LinearMap.congr_fun hh z

end QPainleve.GradedTranslations
