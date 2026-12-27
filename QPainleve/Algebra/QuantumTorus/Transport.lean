/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Graded
public import QPainleve.Algebra.MonoidAlgebra.Twisted.Transport
import QPainleve.LinearAlgebra.Pi.Basic

/-!
# Transport on the completed integral torus module

An intertwiner of the boundary on a single grade extends to the product
and preserves each lower bound on the allowed grades.
-/

public noncomputable section

namespace QPainleve.IntegralTorus

variable {v : ℤ × ℤ}

variable {R : Type*} [CommSemiring R] {q : Rˣ}
  {V W : ℤ → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

variable (A : GradedAction q v V) (B : GradedAction q v W)

@[simp] theorem productAction_Z (g : ℤ × ℤ) :
    A.productAction (Z q g) = (A.productShift g).toLinearMap := by
  rw [Z_def, GradedTranslations.productAction_of]
  rfl

/-- Matching the boundary operator on one grade yields an equivariant
isomorphism of the full products preserving all lower bounds. -/
theorem exists_product_equiv {u : ℤ × ℤ} (hu : degree v u = 1)
    {o : ℤ} (f : V o ≃ₗ[R] W o)
    (hf : A.Intertwines B f.toLinearMap f.toLinearMap (-v.2, v.1) (by simp)) :
    ∃ E : (∀ i, V i) ≃ₗ[R] (∀ i, W i), (∀ x, E x o = f (x o)) ∧
      (∀ z, Function.Semiconj E (A.productAction z) (B.productAction z)) ∧
      ∀ k : ℤ, Set.BijOn E {x | ∀ i < k, x i = 0} {y | ∀ i < k, y i = 0} := by
  obtain ⟨e, ⟨ho, he⟩, _⟩ := GradedTranslations.existsUnique_equiv_extension
    (degree_surjective hu) (f := f) (intertwines_stabilizer A B hu hf)
  exact ⟨LinearEquiv.piCongrRight e, fun x ↦ by rw [LinearEquiv.piCongrRight_apply, ho],
    he.semiconj_productAction, fun k ↦
      LinearEquiv.bijOn_piCongrRight_zero e (Set.Iio k)⟩

/-- If the boundary acts by the same scalar at the chosen grade, every
identification there gives an equivariant product isomorphism preserving
all lower bounds. -/
theorem exists_product_equiv_of_scalar {u : ℤ × ℤ} (hu : degree v u = 1)
    {o : ℤ} (f : V o ≃ₗ[R] W o) {t : R}
    (hA : ∀ x : V o, A.shift (-v.2, v.1) (show degree v _ + o = o by simp) x = t • x)
    (hB : ∀ x : W o, B.shift (-v.2, v.1) (show degree v _ + o = o by simp) x = t • x) :
    ∃ E : (∀ i, V i) ≃ₗ[R] (∀ i, W i), (∀ x, E x o = f (x o)) ∧
      (∀ z, Function.Semiconj E (A.productAction z) (B.productAction z)) ∧
      ∀ k : ℤ, Set.BijOn E {x | ∀ i < k, x i = 0} {y | ∀ i < k, y i = 0} := by
  apply exists_product_equiv A B hu f
  rw [GradedTranslations.intertwines_iff]
  intro x
  rw [hA, hB, map_smul]

end QPainleve.IntegralTorus
