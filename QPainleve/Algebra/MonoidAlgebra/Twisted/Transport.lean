/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.Graded
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic

/-!
# Transport from one grade

A linear map on a single fiber extends uniquely if it intertwines the stabilizer.
Coordinatewise extensions intertwine the twisted algebra action on products.
-/

public noncomputable section

namespace QPainleve.GradedTranslations

variable {G I R : Type*} [AddGroup G] [AddGroup I] [Semiring R]
  {d : G →+ I} {c : G → G → Rˣ} {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  (A : GradedTranslations d c V) (B : GradedTranslations d c W)

/-- The fiber maps intertwine every character. -/
def Compatible (e : ∀ i, V i →ₗ[R] W i) : Prop :=
  ∀ (g : G) (i j : I) (h : d g + i = j),
    A.Intertwines B (e i) (e j) g h

theorem compatible_iff (e : ∀ i, V i →ₗ[R] W i) :
    A.Compatible B e ↔ ∀ (g : G) (i j : I) (h : d g + i = j),
      A.Intertwines B (e i) (e j) g h := Iff.rfl

variable {A B} {o : I} {f : V o →ₗ[R] W o}

/-- A linear map intertwining the stabilizer at one grade extends uniquely
to every grade when the degree map is onto. -/
theorem existsUnique_extension (hd : Function.Surjective d)
    (hf : ∀ g, ∀ h : d g + o = o, A.Intertwines B f f g h) :
    ∃! e : ∀ i, V i →ₗ[R] W i, e o = f ∧ A.Compatible B e := by
  choose t ht using fun i ↦ hd (i - o)
  have he (i) : d (t i) + o = i := by rw [ht, sub_add_cancel]
  let e (i) := (B.shift (t i) (he i)).toLinearMap.comp
    (f.comp (A.shift (t i) (he i)).symm.toLinearMap)
  have hs (i) : A.Intertwines B f (e i) (t i) (he i) := by
    rw [intertwines_iff]
    intro x
    simp [e]
  have hall (i) (g : G) (h : d g + o = i) :
      A.Intertwines B f (e i) g h :=
    (hs i).of_sub h (hf _ _)
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro x
    simpa using (intertwines_iff ..).mp (hall o 0 (by simp)) x
  · rw [compatible_iff]
    intro g i j h
    exact (hall j (g + t i) (by rw [map_add, add_assoc, he, h])).of_add (hs i)
  · rintro e' ⟨ho, hc⟩
    funext i
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (A.shift (t i) (he i)).surjective x
    rw [compatible_iff] at hc
    have hh := (intertwines_iff ..).mp (hc (t i) o i (he i)) y
    rw [ho] at hh
    exact hh.trans ((intertwines_iff ..).mp (hs i) y).symm

/-- An isomorphism of one fiber extends to fiber isomorphisms: each translated
map is the conjugate of the original map by two invertible shifts. -/
theorem existsUnique_equiv_extension (hd : Function.Surjective d) {f : V o ≃ₗ[R] W o}
    (hf : ∀ g, ∀ h : d g + o = o, A.Intertwines B f.toLinearMap f.toLinearMap g h) :
    ∃! e : ∀ i, V i ≃ₗ[R] W i, e o = f ∧ A.Compatible B (fun i ↦ (e i).toLinearMap) := by
  obtain ⟨e, ⟨ho, he⟩, hu⟩ := existsUnique_extension hd hf
  have hb (i : I) : Function.Bijective (e i) := by
    obtain ⟨g, hg⟩ := hd (i - o)
    have h : d g + o = i := by rw [hg, sub_add_cancel]
    have hh := (intertwines_iff ..).mp ((compatible_iff ..).mp he g o i h)
    rw [ho] at hh
    apply (Function.Bijective.of_comp_iff _ (A.shift g h).bijective).mp
    rw [show (e i) ∘ A.shift g h = B.shift g h ∘ f from funext hh]
    exact (B.shift g h).bijective.comp f.bijective
  refine ⟨fun i ↦ LinearEquiv.ofBijective (e i) (hb i),
    ⟨LinearEquiv.toLinearMap_injective ho, he⟩, ?_⟩
  rintro e' ⟨h, hc⟩
  have he' := hu (fun i ↦ (e' i).toLinearMap) ⟨congrArg LinearEquiv.toLinearMap h, hc⟩
  exact funext fun i ↦ LinearEquiv.toLinearMap_injective (congrFun he' i)

/-- Translation on the full product of grades, with output at j read from
the unique input grade sent to j. -/
def productShift (A : GradedTranslations d c V) (g : G) :
    (∀ i, V i) ≃ₗ[R] (∀ i, V i) :=
  (LinearEquiv.piCongrLeft' R V (Equiv.addLeft (d g))).trans
    (LinearEquiv.piCongrRight fun j ↦ A.shift g (show d g + _ = j from
      (Equiv.addLeft (d g)).apply_symm_apply j))

@[simp] theorem productShift_apply (A : GradedTranslations d c V) (g : G) (x : ∀ i, V i) (j : I) :
    A.productShift g x j = A.shift g (show d g + (-d g + j) = j from add_neg_cancel_left _ _)
      (x (-d g + j)) := by rfl

/-- Product transport commutes with the full translations. -/
theorem Compatible.semiconj {e : ∀ i, V i →ₗ[R] W i} (h : A.Compatible B e) (g : G) :
    Function.Semiconj (LinearMap.piMap e) (A.productShift g) (B.productShift g) := by
  intro x
  funext j
  change e j (A.productShift g x j) = B.productShift g (LinearMap.piMap e x) j
  rw [productShift_apply, productShift_apply]
  exact (intertwines_iff ..).mp ((compatible_iff ..).mp h g _ j _) _

theorem productShift_apply_of_eq (A : GradedTranslations d c V) {g : G}
    {i j : I} (h : d g + i = j) (x : ∀ i, V i) :
    A.productShift g x j = A.shift g h (x i) := by
  have he : i = -d g + j := by rw [← h, neg_add_cancel_left]
  subst i
  exact A.productShift_apply g x j

/-- An output of an inverse translation is read from the corresponding forward grade. -/
theorem productShift_symm_apply_of_eq (A : GradedTranslations d c V) {g : G}
    {i j : I} (h : d g + i = j) (x : ∀ i, V i) :
    (A.productShift g).symm x i = (A.shift g h).symm (x j) := by
  rw [LinearEquiv.eq_symm_apply, ← A.productShift_apply_of_eq h, LinearEquiv.apply_symm_apply]

@[simp] theorem productShift_symm_apply (A : GradedTranslations d c V) (g : G)
    (x : ∀ i, V i) (i : I) :
    (A.productShift g).symm x i = (A.shift g rfl).symm (x (d g + i)) :=
  A.productShift_symm_apply_of_eq rfl x

@[simp] theorem productShift_zero (A : GradedTranslations d c V) :
    A.productShift 0 = LinearEquiv.refl R (∀ i, V i) := by
  ext x j
  rw [A.productShift_apply_of_eq (i := j) (by simp), A.zero]
  rfl

/-- On products, composition has the same multiplier as on individual grades. -/
theorem productShift_add (A : GradedTranslations d c V) (a b : G) (x : ∀ i, V i) :
    A.productShift a (A.productShift b x) = (c a b : R) • A.productShift (a + b) x := by
  funext j
  rw [productShift_apply, productShift_apply, A.comp, Pi.smul_apply,
    A.productShift_apply_of_eq (i := -d b + (-d a + j))
      (by rw [map_add, add_assoc, add_neg_cancel_left, add_neg_cancel_left])]

section Algebra

open TauCeti Multiplicative

variable {R : Type*} [CommSemiring R] {α : Multiplicative G → Multiplicative G → Rˣ}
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

end Algebra

end QPainleve.GradedTranslations
