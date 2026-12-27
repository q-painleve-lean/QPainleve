/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Perturbations of filtered isomorphisms

The source and target can have different filtrations and different initial submodules.
This allows the unperturbed equation to lose precision by a bounded amount.
-/

public section

namespace TauCeti.IsCompleteFiltration

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S}
  {F : ℕ → Submodule R M} {G : ℕ → Submodule S N}

/-- A perturbation of strictly higher filtration degree preserves bijectivity between
the initial steps of a complete source and a separated target. -/
theorem bijOn_sub_of_bijOn (hF : IsCompleteFiltration F) (ha : Antitone G)
    (hs : ∀ y, (∀ n, y ∈ G n) → y = 0) {f g : M →ₛₗ[σ] N}
    (hf : ∀ n, Set.BijOn f (F n) (G n))
    (hg : ∀ n, Set.MapsTo g (F n) (G (n + 1))) :
    Set.BijOn (f - g) (F 0) (G 0) := by
  refine hF.bijOn_of_graded hs _ (fun n x hx ↦
    (G n).sub_mem ((hf n).mapsTo hx) (ha (Nat.le_succ n) (hg n hx))) ?_ ?_
  · intro n x hx h
    have hu : f x ∈ G (n + 1) := by
      simpa using (G (n + 1)).add_mem h (hg n hx)
    obtain ⟨y, hy, he⟩ := (hf (n + 1)).surjOn hu
    rwa [← (hf n).injOn (hF.antitone (Nat.le_succ n) hy) hx he]
  · intro n y hy
    obtain ⟨x, hx, rfl⟩ := (hf n).surjOn hy
    exact ⟨x, hx, by simpa using hg n hx⟩

/-- Solve an additive correction equation inside the first step of a complete filtration. -/
theorem exists_add_apply_eq_neg (hF : IsCompleteFiltration F) {x : M} (hx : x ∈ F 0)
    (T : Module.End R M) (ht : ∀ n, ∀ y ∈ F n, T y ∈ F (n + 1)) :
    ∃ y ∈ F 0, y + T y = -x := by
  have hb := hF.bijOn_one_sub (T := -T) (by
    rintro n _ ⟨y, hy, rfl⟩
    exact (F (n + 1)).neg_mem (ht n y hy))
  obtain ⟨y, hy, he⟩ := hb.surjOn ((F 0).neg_mem hx)
  exact ⟨y, hy, by simpa using he⟩

end TauCeti.IsCompleteFiltration

namespace TauCeti.IsCompleteFiltration

variable {R A : Type*} [Ring R] [Ring A] [Module R A] {F : ℕ → Submodule R A}

/-- A right inverse congruent to one for a perturbation raising the filtration
by left multiplication. -/
theorem exists_mul_one_add_eq_one [SMulCommClass R A A] (hF : IsCompleteFiltration F)
    {x : A} (hx : x ∈ F 0) (hl : ∀ n, ∀ y ∈ F n, x * y ∈ F (n + 1)) :
    ∃ y ∈ F 0, (1 + x) * (1 + y) = 1 := by
  obtain ⟨y, hy, he⟩ := hF.exists_add_apply_eq_neg hx (LinearMap.mulLeft R x) hl
  change y + x * y = -x at he
  exact ⟨y, hy, by rw [mul_add, mul_one, add_mul, one_mul, add_assoc, he, add_neg_cancel,
    add_zero]⟩

/-- An element raising a complete filtration on both sides gives a unit after
adding one, even when the initial step is a proper submodule. -/
theorem isUnit_one_add_of_mul_mem [SMulCommClass R A A] [IsScalarTower R A A]
    (hF : IsCompleteFiltration F) {x : A} (hx : x ∈ F 0)
    (hl : ∀ n, ∀ y ∈ F n, x * y ∈ F (n + 1))
    (hr : ∀ n, ∀ y ∈ F n, y * x ∈ F (n + 1)) : IsUnit (1 + x) := by
  obtain ⟨y, _, hy⟩ := hF.exists_mul_one_add_eq_one hx hl
  obtain ⟨z, _, he⟩ := hF.exists_add_apply_eq_neg hx (LinearMap.mulRight R x) hr
  change z + z * x = -x at he
  have hz : (1 + z) * (1 + x) = 1 := by
    rw [add_mul, one_mul, mul_add, mul_one, add_assoc, he, add_neg_cancel, add_zero]
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨1 + y, hy⟩, ⟨1 + z, hz⟩⟩

end TauCeti.IsCompleteFiltration
