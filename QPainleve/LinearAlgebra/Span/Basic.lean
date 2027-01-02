/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Generating sets and tests on generators -/

public section

namespace Submodule

/-- A spanning set for a nontrivial module contains a nonzero vector. -/
theorem nonempty_sdiff_zero_of_span_eq_top {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] {s : Set M} (h : span R s = ⊤) :
    (s \ {0}).Nonempty := by
  by_contra! he
  rw [← span_sdiff_singleton_zero (s := s), he, span_empty] at h
  exact bot_ne_top h

end Submodule

/-- A square with semilinear horizontal arrows and linear vertical arrows can be
checked on generating families. Only the upper left family needs to span. -/
theorem LinearMap.comp_eq_iff_on_generators_of_span_range_eq_top
    {A B P Q P' Q' : Type*} [Semiring A] [Semiring B] {τ : A →+* B}
    [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module B Q]
    [AddCommMonoid P'] [Module A P'] [AddCommMonoid Q'] [Module B Q']
    {M N M' N' : Sort*} {i : M → P} {j : N → Q} {i' : M' → P'} {j' : N' → Q'}
    {e : M → N} {e' : M' → N'} {b : M → M'} {c : N → N'}
    {D : P →ₛₗ[τ] Q} {T : P' →ₛₗ[τ] Q'} {u : P →ₗ[A] P'} {v : Q →ₗ[B] Q'}
    (hi : Submodule.span A (Set.range i) = ⊤)
    (hD : ∀ x, D (i x) = j (e x)) (hT : ∀ x, T (i' x) = j' (e' x))
    (hu : ∀ x, u (i x) = i' (b x)) (hv : ∀ y, v (j y) = j' (c y)) :
    (∀ x, v (D x) = T (u x)) ↔ ∀ x, j' (c (e x)) = j' (e' (b x)) := by
  refine ⟨fun H x ↦ by simpa only [hD, hu, hv, hT] using H (i x), fun H ↦ ?_⟩
  have he : v.comp D = T.comp u := by
    apply LinearMap.ext_on_range hi
    intro x
    simp only [LinearMap.comp_apply, hD, hu, hv, hT, H]
  exact LinearMap.congr_fun he

/-- Checking semiconjugacy of a semilinear map reduces to checking it on
any spanning family of the source. -/
theorem LinearMap.semiconj_comp_iff_of_span_range_eq_top
    {R S N P : Type*} [Semiring R] [Semiring S] {τ : R →+* S}
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module S P]
    (g : N →ₛₗ[τ] P) {M : Type*} {f : M → N} (hf : Submodule.span R (Set.range f) = ⊤)
    {a : M → M} {b : Module.End R N} (hab : Function.Semiconj f a b)
    (c : Module.End S P) :
    Function.Semiconj (g ∘ f) a c ↔ Function.Semiconj g b c := by
  have h := LinearMap.comp_eq_iff_on_generators_of_span_range_eq_top
    (D := g) (T := g) (u := b) (v := c) (i := f) (i' := f)
    (j := _root_.id) (j' := _root_.id) (e := g ∘ f) (e' := g ∘ f) (b := a) (c := c)
    hf (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ (hab x).symm) (fun _ ↦ rfl)
  exact ((forall_congr' fun _ ↦ eq_comm).trans h.symm).trans (forall_congr' fun _ ↦ eq_comm)
