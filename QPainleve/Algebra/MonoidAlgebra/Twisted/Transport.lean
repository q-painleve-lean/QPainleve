/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.Graded
public import Mathlib.LinearAlgebra.Pi

/-!
# Transport from one grade

An isomorphism on a single fiber extends uniquely if it intertwines the
stabilizer. The resulting product equivalence acts on every tail of the grading.
-/

public noncomputable section

namespace QPainleve.GradedTranslations

variable {G I R : Type*} [AddGroup G] [AddGroup I] [CommSemiring R]
  {d : G →+ I} {c : G → G → Rˣ} {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  (A : GradedTranslations d c V) (B : GradedTranslations d c W)

/-- The fiber equivalences intertwine every character. -/
@[expose] def Compatible (e : ∀ i, V i ≃ₗ[R] W i) : Prop :=
  ∀ (g : G) (i j : I) (h : d g + i = j),
    A.Intertwines B (e i).toLinearMap (e j).toLinearMap g h

variable {A B} {o : I} {f : V o ≃ₗ[R] W o}

/-- An isomorphism intertwining the stabilizer at one grade extends uniquely
to every grade when the degree map is onto. -/
theorem existsUnique_extension (hd : Function.Surjective d)
    (hf : ∀ g, ∀ h : d g + o = o, A.Intertwines B f.toLinearMap f.toLinearMap g h) :
    ∃! e : ∀ i, V i ≃ₗ[R] W i, e o = f ∧ A.Compatible B e := by
  choose t ht using fun i ↦ hd (i - o)
  have he (i) : d (t i) + o = i := by rw [ht, sub_add_cancel]
  let e (i) := ((A.shift (t i) (he i)).symm.trans f).trans (B.shift (t i) (he i))
  have hs (i) : A.Intertwines B f.toLinearMap (e i).toLinearMap (t i) (he i) := by
    intro x
    simp [e]
  have hall (i) (g : G) (h : d g + o = i) :
      A.Intertwines B f.toLinearMap (e i).toLinearMap g h :=
    (hs i).of_sub h (hf _ _)
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · ext x
    simpa [A.zero, B.zero] using hall o 0 (by simp) x
  · intro g i j h
    exact (hall j (g + t i) (by rw [map_add, add_assoc, he, h])).of_add (hs i)
  · rintro e' ⟨ho, hc⟩
    funext i
    ext x
    obtain ⟨y, rfl⟩ := (A.shift (t i) (he i)).surjective x
    have hh := hc (t i) o i (he i) y
    rw [ho] at hh
    exact hh.trans (hs i y).symm

/-- Translation on the full product of grades, with output at j read from
the unique input grade sent to j. -/
def productShift (A : GradedTranslations d c V) (g : G) :
    (∀ i, V i) ≃ₗ[R] (∀ i, V i) :=
  (LinearEquiv.piCongrLeft' R V (Equiv.addLeft (d g))).trans
    (LinearEquiv.piCongrRight fun j ↦ A.shift g (show d g + _ = j from
      (Equiv.addLeft (d g)).apply_symm_apply j))

theorem productShift_apply (A : GradedTranslations d c V) (g : G) (x : ∀ i, V i) (j : I) :
    A.productShift g x j = A.shift g (show d g + (-d g + j) = j from add_neg_cancel_left _ _)
      (x (-d g + j)) := by rfl

/-- Product transport commutes with the full translations. -/
theorem Compatible.semiconj {e : ∀ i, V i ≃ₗ[R] W i} (h : A.Compatible B e) (g : G) :
    Function.Semiconj (LinearEquiv.piCongrRight e) (A.productShift g) (B.productShift g) := by
  intro x
  funext j
  rw [LinearEquiv.piCongrRight_apply, productShift_apply, productShift_apply,
    LinearEquiv.piCongrRight_apply]
  exact h g _ j _ _

omit [AddGroup I] in
/-- Vanishing off any prescribed set is preserved and reflected, in particular
for the tails corresponding to regular lattices and their shifts. -/
theorem bijOn_piCongrRight_zero (e : ∀ i, V i ≃ₗ[R] W i) (s : Set I) :
    Set.BijOn (LinearEquiv.piCongrRight e) {x | ∀ i ∈ s, x i = 0} {y | ∀ i ∈ s, y i = 0} := by
  apply (LinearEquiv.piCongrRight e).toEquiv.bijOn
  intro x
  simp

theorem productShift_apply_of_eq (A : GradedTranslations d c V) {g : G}
    {i j : I} (h : d g + i = j) (x : ∀ i, V i) :
    A.productShift g x j = A.shift g h (x i) := by
  have he : i = -d g + j := by rw [← h, neg_add_cancel_left]
  subst i
  exact A.productShift_apply g x j

@[simp] theorem productShift_zero (A : GradedTranslations d c V) (x : ∀ i, V i) :
    A.productShift 0 x = x := by
  funext j
  rw [A.productShift_apply_of_eq (i := j) (by simp), A.zero]

/-- On products, composition has the same multiplier as on individual grades. -/
theorem productShift_add (A : GradedTranslations d c V) (a b : G) (x : ∀ i, V i) :
    A.productShift a (A.productShift b x) = (c a b : R) • A.productShift (a + b) x := by
  funext j
  rw [productShift_apply, productShift_apply, A.comp, Pi.smul_apply,
    A.productShift_apply_of_eq (i := -d b + (-d a + j))
      (by rw [map_add, add_assoc, add_neg_cancel_left, add_neg_cancel_left])]

end QPainleve.GradedTranslations
