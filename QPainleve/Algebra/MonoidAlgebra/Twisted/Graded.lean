/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Twisted translations of a graded family

A character of degree d identifies the fibers at i and d + i. Explicit endpoints
allow composition without transporting along associativity of addition.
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

end GradedTranslations

end QPainleve
