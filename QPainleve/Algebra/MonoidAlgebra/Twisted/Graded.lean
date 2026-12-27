/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Twisted translations of a graded family

A character of degree d identifies the fibers at i and d + i. Explicit endpoints
allow composition without transporting along associativity of addition. If the
degree map is onto, an intertwiner on one fiber extends uniquely to the whole
family as soon as it intertwines the stabilizer of that grade.
-/

public section

namespace QPainleve

/-- A graded family with invertible translations whose composition is twisted
by fixed scalar units. -/
@[ext] structure GradedTranslations {G I : Type*} [AddGroup G] [AddGroup I]
    {R : Type*} [Semiring R] (d : G →+ I) (c : G → G → Rˣ)
    (V : I → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] where
  /-- Translation along a character of the specified degree. -/
  shift (g : G) {i j : I} (h : d g + i = j) : V i ≃ₗ[R] V j
  /-- The identity character acts trivially. -/
  zero (i : I) (x : V i) : shift 0 (show d 0 + i = i by rw [map_zero, zero_add]) x = x
  /-- Composition agrees with translation by the sum up to the factor c. -/
  comp (f g : G) {i j k : I} (hf : d f + j = k) (hg : d g + i = j) (x : V i) :
    shift f hf (shift g hg x) =
      (c f g : R) • shift (f + g) (show d (f + g) + i = k by rw [map_add, add_assoc, hg, hf]) x

namespace GradedTranslations

attribute [simp] zero

variable {G I R : Type*} [AddGroup G] [AddGroup I] [Semiring R]
  {d : G →+ I} {c : G → G → Rˣ} {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  (A : GradedTranslations d c V) (B : GradedTranslations d c W)

/-- Compatibility of fiber maps with a single translation. -/
def Intertwines {i j : I} (e : V i →ₗ[R] W i) (f : V j →ₗ[R] W j)
    (g : G) (hg : d g + i = j) : Prop :=
  ∀ x, f (A.shift g hg x) = B.shift g hg (e x)

theorem intertwines_iff {i j : I} (e : V i →ₗ[R] W i) (f : V j →ₗ[R] W j)
    (g : G) (hg : d g + i = j) :
    A.Intertwines B e f g hg ↔ ∀ x, f (A.shift g hg x) = B.shift g hg (e x) := Iff.rfl

section

variable {A B} {i j k : I} {e : V i →ₗ[R] W i} {f : V j →ₗ[R] W j} {l : V k →ₗ[R] W k}
  {a b : G} {ha : d a + j = k} {hb : d b + i = j}

/-- The two scalar factors cancel when composing intertwiners. -/
theorem Intertwines.add (h : A.Intertwines B f l a ha) (h' : A.Intertwines B e f b hb) :
    A.Intertwines B e l (a + b) (by rw [map_add, add_assoc, hb, ha]) := by
  rw [intertwines_iff] at h h' ⊢
  intro x
  have he := h (A.shift b hb x)
  rw [h' x, A.comp, B.comp, map_smul] at he
  simpa only [smul_smul, Units.inv_mul, one_smul] using
    congrArg (fun y : W k ↦ (↑(c a b)⁻¹ : R) • y) he

/-- Compatibility can be cancelled on the source side because translations
are surjective. -/
theorem Intertwines.of_add (h : A.Intertwines B e l (a + b)
    (by rw [map_add, add_assoc, hb, ha])) (h' : A.Intertwines B e f b hb) :
    A.Intertwines B f l a ha := by
  rw [intertwines_iff] at h h' ⊢
  intro y
  obtain ⟨x, rfl⟩ := (A.shift b hb).surjective y
  rw [h' x, A.comp, B.comp, map_smul, h x]

/-- If two translations out of the same source have the same target, the
intertwining condition transfers from the first to the second when their
left difference intertwines at the source. -/
theorem Intertwines.of_sub {g : G} {hg : d g + i = j} {a : G} (ha : d a + i = j)
    (h : A.Intertwines B e f g hg)
    (hk : A.Intertwines B e e (-g + a)
      (by rw [map_add, map_neg, add_assoc, ha, ← hg, neg_add_cancel_left])) :
    A.Intertwines B e f a ha := by
  simpa only [add_neg_cancel_left] using h.add hk

/-- It suffices to check a single generator of the stabilizer. -/
theorem Intertwines.zsmul {g : G} {hg : d g + i = i} (h : A.Intertwines B e e g hg)
    (n : ℤ) (hn : d (n • g) + i = i) : A.Intertwines B e e (n • g) hn := by
  have hd : d g = 0 := add_right_cancel (hg.trans (zero_add i).symm)
  induction n using Int.induction_on with
  | zero =>
    simp only [zero_smul, intertwines_iff, A.zero, B.zero, implies_true]
  | succ n ih =>
    have he := (ih (by simp [hd])).add h
    simpa only [add_zsmul, one_zsmul] using he
  | pred n ih =>
    apply Intertwines.of_add (hb := hg) _ h
    simpa only [sub_zsmul, one_zsmul, neg_add_cancel_right] using ih (by simp [hd])

end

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

end GradedTranslations

end QPainleve
