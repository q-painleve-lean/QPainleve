/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Colimit.Module.Iterate
import TauCeti.LinearAlgebra.End.Basic

/-!
# Exactness of iterate colimits

Passing to iterate colimits preserves exact pairs of intertwining maps.
For additive groups the induced map is bijective precisely when powers of the source endomorphism
kill each element of the kernel and powers of the target endomorphism
carry each element into the range. The exponents may depend on the element.
-/

public section

namespace Module.End.IterateColimit

variable {R M N P : Type*} [Semiring R]

section

variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] (T : Module.End R M) (S : Module.End R N) (U : Module.End R P)
  (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T)

/-- The canonical map is bijective precisely when the endomorphism
was invertible to begin with. -/
theorem of_bijective_iff : Function.Bijective (of T) ↔ Function.Bijective T := by
  refine ⟨fun h ↦ ?_, of_bijective⟩
  have he : of T ∘ T = linearEquiv T ∘ of T :=
    funext fun x ↦ (linearEquiv_of x).symm
  rw [← h.of_comp_iff', he]
  exact (linearEquiv T).bijective.comp h

/-- A representative at any stage belongs to the induced range if and
only if a power takes it into the original range. -/
theorem mk_mem_range_map_iff (n : ℕ) (y : N) :
    mk S n y ∈ LinearMap.range (map T S f hf) ↔
      ∃ k : ℕ, (S ^ k) y ∈ LinearMap.range f := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨m, x, rfl⟩ := exists_eq_mk z
    rw [map_mk, ← mk_add_pow_apply n m y, ← mk_add_pow_apply m n (f x), add_comm m n,
      mk_eq_mk_iff] at hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k + m, (T ^ (k + n)) x, ?_⟩
    rw [← Module.End.pow_apply_of_comp_eq hf.symm (k + n) x, pow_add, pow_add]
    exact hk
  · rintro ⟨k, x, hx⟩
    exact ⟨mk T (n + k) x, by rw [map_mk, hx, mk_add_pow_apply]⟩

/-- An exact pair of intertwining maps induces an exact pair on iterate colimits. -/
theorem map_exact (g : N →ₗ[R] P) (hg : U ∘ₗ g = g ∘ₗ S) (h : Function.Exact f g) :
    Function.Exact (map T S f hf) (map S U g hg) := by
  intro z
  obtain ⟨n, y, rfl⟩ := exists_eq_mk z
  change map S U g hg (mk S n y) = 0 ↔ mk S n y ∈ LinearMap.range (map T S f hf)
  rw [map_mk, mk_eq_zero_iff, mk_mem_range_map_iff]
  refine exists_congr fun k ↦ ?_
  rw [Module.End.pow_apply_of_comp_eq hg.symm k y]
  exact h ((S ^ k) y)

/-- Surjectivity on iterate colimits means that every element eventually enters the range. -/
theorem map_surjective_iff :
    Function.Surjective (map T S f hf) ↔ ∀ y, ∃ k : ℕ, (S ^ k) y ∈ LinearMap.range f := by
  refine ⟨fun h y ↦ ?_, map_surjective f hf⟩
  exact (mk_mem_range_map_iff T S f hf 0 y).mp (h _)

/-- Two elements identified by the original map must eventually agree. -/
theorem map_injective_iff :
    Function.Injective (map T S f hf) ↔
      ∀ x y, f x = f y → ∃ k : ℕ, (T ^ k) x = (T ^ k) y := by
  refine ⟨fun h x y he ↦ of_eq_of_iff.mp (h ?_), map_injective f hf⟩
  rw [map_of, map_of, he]

/-- The transition endomorphism induces the canonical automorphism of its colimit. -/
@[simp] theorem map_self_apply (z : IterateColimit T) :
    map T T T rfl z = linearEquiv T z := by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  rw [map_mk, linearEquiv_mk]

end

section

variable {Q : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    {T : Module.End R M} {S : Module.End R N} {U : Module.End R P} {V : Module.End R Q}
    {f : M →ₗ[R] N} {g : P →ₗ[R] Q}
    {hf : S ∘ₗ f = f ∘ₗ T} {hg : V ∘ₗ g = g ∘ₗ U}
    {hS : Function.Bijective S} {hV : Function.Bijective V}
    {hi : ∀ x y, f x = f y → ∃ k : ℕ, (T ^ k) x = (T ^ k) y}
    {hj : ∀ x y, g x = g y → ∃ k : ℕ, (U ^ k) x = (U ^ k) y}
    {hs : ∀ y, ∃ k : ℕ, (S ^ k) y ∈ LinearMap.range f}
    {ht : ∀ y, ∃ k : ℕ, (V ^ k) y ∈ LinearMap.range g}

/-- A commutative square of intertwining maps commutes with the identifications
of the two iterate colimits with their respective targets. -/
theorem equivOfBijective_naturality (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (ha : U ∘ₗ a = a ∘ₗ T) (hb : b ∘ₗ S = V ∘ₗ b) (h : b ∘ₗ f = g ∘ₗ a)
    (z : IterateColimit T) :
    b (equivOfBijective f hf hS hi hs z) =
      equivOfBijective g hg hV hj ht (map T U a ha z) := by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  apply hV.injective.iterate n
  rw [← FunLike.coe_pow_eq_iterate, map_mk, pow_apply_equivOfBijective_mk,
    Module.End.pow_apply_of_comp_eq hb n, pow_apply_equivOfBijective_mk]
  exact LinearMap.congr_fun h x

end

variable [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
  (T : Module.End R M) (S : Module.End R N) (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T)

/-- Injectivity on iterate colimits means that some power of `T` kills each kernel element. -/
theorem map_injective_iff_ker :
    Function.Injective (map T S f hf) ↔ ∀ x, f x = 0 → ∃ k : ℕ, (T ^ k) x = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    exact mk_eq_zero_iff.mp (h (mk T 0 x) (by rw [map_mk, hx, map_zero]))
  · intro h z hz
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [map_mk, mk_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    rw [Module.End.pow_apply_of_comp_eq hf.symm k x] at hk
    obtain ⟨m, hm⟩ := h _ hk
    exact mk_eq_zero_iff.mpr ⟨m + k, by rw [pow_add]; exact hm⟩

end Module.End.IterateColimit
