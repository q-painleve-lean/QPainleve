/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-! # The multiplicative splitting of a short exact sequence with a retraction -/

public section

namespace Function.MulExact

variable {A B G : Type*} [Group A] [MulOneClass B] [Group G]
    {i : A → G} {p : G →* B} {r : G →* A}

/-- A homomorphic retraction on the kernel of a surjection supplies the
second coordinate of a direct product decomposition. -/
@[to_additive /-- An additive retraction on the kernel of a surjection supplies the
second coordinate of a direct product decomposition. -/]
theorem bijective_prod_of_leftInverse (h : MulExact i p) (hp : Surjective p)
    (hr : LeftInverse r i) : Bijective (p.prod r) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod]
    refine bot_unique fun x hx ↦ ?_
    have e (y : G) (hy : p y = 1) : i (r y) = y := by
      obtain ⟨a, rfl⟩ := (h y).mp hy
      rw [hr a]
    exact (e x hx.1).symm.trans ((congrArg i (hx.2.trans (map_one r).symm)).trans
      (e 1 (map_one p)))
  · rintro ⟨b, a⟩
    obtain ⟨x, hx⟩ := hp b
    exact ⟨x * i ((r x)⁻¹ * a), Prod.ext
      (by simp [h.apply_apply_eq_one, hx]) (by simp [hr _])⟩

variable (h : MulExact i p) (hp : Surjective p) (hr : LeftInverse r i)

/-- The splitting determined by the retraction, with no choice of section of `p`. -/
@[to_additive /-- The splitting determined by the retraction, with no choice of section of `p`. -/]
noncomputable def prodMulEquivOfLeftInverse : G ≃* B × A :=
  MulEquiv.ofBijective (p.prod r) (h.bijective_prod_of_leftInverse hp hr)

@[to_additive (attr := simp)]
theorem prodMulEquivOfLeftInverse_apply (x : G) :
    h.prodMulEquivOfLeftInverse hp hr x = (p x, r x) := by rfl

@[to_additive (attr := simp)]
theorem apply_prodMulEquivOfLeftInverse_symm_fst (z : B × A) :
    p ((h.prodMulEquivOfLeftInverse hp hr).symm z) = z.1 :=
  congrArg Prod.fst ((h.prodMulEquivOfLeftInverse hp hr).apply_symm_apply z)

@[to_additive (attr := simp)]
theorem apply_prodMulEquivOfLeftInverse_symm_snd (z : B × A) :
    r ((h.prodMulEquivOfLeftInverse hp hr).symm z) = z.2 :=
  congrArg Prod.snd ((h.prodMulEquivOfLeftInverse hp hr).apply_symm_apply z)

/-- Changing the second coordinate multiplies a lift by a kernel element. -/
@[to_additive /-- Changing the second coordinate adds a kernel element to a lift. -/]
theorem prodMulEquivOfLeftInverse_symm_apply (x : G) (a : A) :
    (h.prodMulEquivOfLeftInverse hp hr).symm (p x, a) = x * i ((r x)⁻¹ * a) := by
  rw [MulEquiv.symm_apply_eq]
  simp [h.apply_apply_eq_one, hr _]

end Function.MulExact
