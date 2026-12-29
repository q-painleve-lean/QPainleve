/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Colimit.Module.Iterate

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

/-- An exact pair of intertwining maps induces an exact pair on iterate colimits. -/
theorem map_exact (g : N →ₗ[R] P) (hg : U ∘ₗ g = g ∘ₗ S) (h : Function.Exact f g) :
    Function.Exact (map T S f hf) (map S U g hg) := by
  intro z
  constructor
  · obtain ⟨n, y, rfl⟩ := exists_eq_mk z
    rw [map_mk, mk_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hy : g ((S ^ k) y) = 0 :=
      (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hg k) y).symm.trans hk
    obtain ⟨x, hx⟩ := (h _).mp hy
    exact ⟨mk T (n + k) x, by rw [map_mk, hx, mk_add_pow_apply]⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨n, x, rfl⟩ := exists_eq_mk w
    rw [map_mk, map_mk, h.apply_apply_eq_zero, map_zero]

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
    rw [← show (S ^ (k + n)) (f x) = f ((T ^ (k + n)) x) from
      LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hf (k + n)) x,
      pow_add, pow_add]
    exact hk
  · rintro ⟨k, x, hx⟩
    exact ⟨mk T (n + k) x, by rw [map_mk, hx, mk_add_pow_apply]⟩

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

/-- Eventual equality and eventual membership in the range characterize bijectivity. -/
theorem map_bijective_iff :
    Function.Bijective (map T S f hf) ↔
      (∀ x y, f x = f y → ∃ k : ℕ, (T ^ k) x = (T ^ k) y) ∧
        ∀ y, ∃ k : ℕ, (S ^ k) y ∈ LinearMap.range f :=
  and_congr (map_injective_iff T S f hf) (map_surjective_iff T S f hf)

end

variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (T : Module.End R M) (S : Module.End R N) (f : M →ₗ[R] N) (hf : S ∘ₗ f = f ∘ₗ T)

/-- Injectivity on iterate colimits means that some power of `T` kills each kernel element. -/
theorem map_injective_iff_ker :
    Function.Injective (map T S f hf) ↔ ∀ x, f x = 0 → ∃ k : ℕ, (T ^ k) x = 0 := by
  rw [map_injective_iff]
  constructor
  · intro h x hx
    simpa using h x 0 (hx.trans (map_zero f).symm)
  · intro h x y hxy
    obtain ⟨k, hk⟩ := h (x - y) (by rw [map_sub, hxy, sub_self])
    exact ⟨k, by rwa [map_sub, sub_eq_zero] at hk⟩

/-- The kernel and range criteria together characterize bijectivity on iterate colimits. -/
theorem map_bijective_iff_ker :
    Function.Bijective (map T S f hf) ↔
      (∀ x, f x = 0 → ∃ k : ℕ, (T ^ k) x = 0) ∧
        ∀ y, ∃ k : ℕ, (S ^ k) y ∈ LinearMap.range f :=
  and_congr (map_injective_iff_ker T S f hf) (map_surjective_iff T S f hf)

end Module.End.IterateColimit
