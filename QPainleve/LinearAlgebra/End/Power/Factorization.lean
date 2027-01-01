/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-! # Factoring powers of linear endomorphisms through a function -/

public section

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : Module.End R M) {m : ℕ}

/-- A surjection on the right of a period factorization does not
affect the image of the period. -/
theorem range_pow_eq_range_of_apply {g : Module.End R M} {e : M → M} (hs : Function.Surjective e)
    (he : ∀ x, (f ^ m) x = g (e x)) :
    LinearMap.range (f ^ m) = LinearMap.range g := by
  apply SetLike.coe_injective
  rw [LinearMap.coe_range, LinearMap.coe_range, show ⇑(f ^ m) = g ∘ e from funext he,
    Set.range_comp, hs.range_eq, Set.image_univ]

/-- An injective factorization of a positive period detects injectivity
of the operator itself. -/
theorem injective_of_pow_apply {g : Module.End R M} {e : M → M} (hi : Function.Injective e)
    (he : ∀ x, (f ^ m) x = g (e x)) (hg : Function.Injective g) (hm : 0 < m) :
    Function.Injective f := by
  apply Module.End.injective_of_iterate_injective hm.ne'
  rw [show ⇑(f ^ m) = g ∘ e from funext he]
  exact hg.comp hi

end Module.End
