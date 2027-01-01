/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Generating sets and images under scalar actions -/

public section

namespace Submodule

/-- A spanning set for a nontrivial module contains a nonzero vector. -/
theorem nonempty_sdiff_zero_of_span_eq_top {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Nontrivial M] {s : Set M} (h : span R s = ⊤) :
    (s \ {0}).Nonempty := by
  by_contra! he
  rw [← span_sdiff_singleton_zero (s := s), he, span_empty] at h
  exact bot_ne_top h

/-- An additive map carrying every source scalar action to a target scalar
action preserves the span of the image when the source set is enlarged to its span. -/
theorem span_image_span_of_map_smul {R S M N : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (f : M →+ N)
    (hf : ∀ r : R, ∃ t : S, ∀ x, f (r • x) = t • f x) (s : Set M) :
    span S (f '' (span R s : Set M)) = span S (f '' s) := by
  refine le_antisymm ?_ (span_mono (Set.image_mono subset_span))
  refine span_le.mpr (Set.image_subset_iff.mpr fun x hx ↦ ?_)
  change f x ∈ span S (f '' s)
  induction hx using span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    obtain ⟨t, ht⟩ := hf r
    rw [ht]
    exact Submodule.smul_mem _ _ hx

/-- Two scalar towers through a common monoid identify the action on the image. -/
theorem _root_.LinearMap.map_smul_eq_smul_one_smul_of_tower {R A S B M N : Type*}
    [Semiring A] [Monoid S] [Monoid B]
    [SMul R A] [SMul R S] [SMul R B] [MulAction A B] [MulAction S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [AddCommMonoid M] [SMul R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [MulAction S N] [MulAction B N]
    [IsScalarTower A B N] [IsScalarTower S B N]
    (f : M →ₗ[A] N) (r : R) (x : M) : f (r • x) = (r • (1 : S)) • f x := by
  rw [← smul_one_smul A r x, map_smul, ← smul_one_smul B (r • (1 : A)),
    ← smul_one_smul B (r • (1 : S)), smul_one_smul A, smul_one_smul S]

/-- Along two scalar towers through a common monoid, passing to the
source span does not enlarge the target span of the image. No action
of the source scalars on the target module is required. -/
theorem span_image_span_of_tower {R A S B M N : Type*}
    [Semiring R] [Semiring A] [Semiring S] [Monoid B]
    [SMul R A] [SMul R S] [SMul R B] [MulAction A B] [MulAction S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [Module S N] [MulAction B N]
    [IsScalarTower A B N] [IsScalarTower S B N]
    (f : M →ₗ[A] N) (s : Set M) :
    span S (f '' (span R s : Set M)) = span S (f '' s) :=
  span_image_span_of_map_smul f.toAddMonoidHom
    (fun r ↦ ⟨r • (1 : S), f.map_smul_eq_smul_one_smul_of_tower (B := B) r⟩) s

end Submodule

open scoped Pointwise

/-- An intertwining function carries a scaled set to an image whose span
is the corresponding translate. No additive structure on the source is needed. -/
theorem Function.Semiconj.span_image_smul {M N A B : Type*} [SMul A M] [Monoid B]
    [AddCommMonoid N] [DistribMulAction B N] {f : M → N} {u : A} {v : B}
    (h : Function.Semiconj f (u • ·) (v • ·)) (S : Type*) [Semiring S] [Module S N]
    [SMulCommClass B S N] (s : Set M) :
    Submodule.span S (f '' (u • s)) = v • Submodule.span S (f '' s) := by
  rw [← Set.image_smul, Set.image_comm h, Set.image_smul, Submodule.span_smul]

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
