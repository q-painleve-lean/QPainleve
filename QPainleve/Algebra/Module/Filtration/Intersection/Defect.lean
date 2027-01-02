/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection

/-!
# The intertwining equation between two simultaneous cuts

To test a partial shift, tighten the source cut so that both arguments
are defined, and relax the target cut so that both values can be compared.
The resulting equation takes values in a Hom between intersections.
-/

public noncomputable section

open LinearMap

namespace Submodule

section

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {P : ι → ℤ → Submodule R M} {T : M ≃ₗ[R] M} {b : ι → ℤ}

/-- The domain of the partial shift is a simultaneous cut. -/
theorem inf_comap_intersectionStep (ha : ∀ i, Antitone (P i))
    (ht : ∀ i n, (P i n).map T.toLinearMap = P i (n + b i)) (c : ι → ℤ) :
    intersectionStep P c ⊓ (intersectionStep P c).comap T.toLinearMap =
      intersectionStep P (c ⊔ (c - b)) := by
  have h := map_intersectionStep ht (c - b)
  rw [sub_add_cancel] at h
  rw [← h, comap_map_eq_of_injective T.injective, h, intersectionStep_inf ha]

end

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    {T : M ≃ₗ[R] M} {S : Module.End R N} {b : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (ha' : ∀ i, Antitone (Q i))
    (ht : ∀ i n, (P i n).map T.toLinearMap = P i (n + b i))
    (hs : ∀ i n, (Q i n).map S ≤ Q i (n + b i))
    (c d : ι → ℤ)

local notation "U" => intersectionStep P c
local notation "V" => intersectionStep Q d
local notation "D" => intersectionStep P (c ⊔ (c - b))
local notation "W" => intersectionStep Q (d ⊓ (d + b))

private def shiftOut : V →ₗ[R] W :=
  S.restrict (show V ≤ (W).comap S from map_le_iff_le_comap.mp <| by
    refine le_trans ?_ (antitone_intersectionStep Q ha' inf_le_right)
    exact (le_intersectionStep_iff Q).mpr fun i ↦
      (map_mono (intersectionStep_le Q i)).trans (hs i _))

private def shiftIn : D →ₗ[R] U :=
  T.toLinearMap.restrict (show D ≤ (U).comap T.toLinearMap from
    (inf_comap_intersectionStep ha ht c).ge.trans inf_le_right)

/-- The difference between applying the map before and after the shift. -/
def intersectionStepDefect : (U →ₗ[R] V) →ₗ[R] D →ₗ[R] W :=
  (compRight R (inclusion (antitone_intersectionStep Q ha' inf_le_left))).comp
    (lcomp R V (shiftIn ha ht c)) -
  (compRight R (shiftOut ha' hs d)).comp
    (lcomp R V (inclusion (antitone_intersectionStep P ha le_sup_left)))

local notation "δ" => intersectionStepDefect ha ha' ht hs c d

/-- Evaluate the equation in the ambient module. -/
@[simp] theorem coe_intersectionStepDefect_apply (f : U →ₗ[R] V) (x : D) :
    (δ f x).val =
      (f ⟨T x.val, (inf_comap_intersectionStep ha ht c).ge x.prop |>.2⟩).val -
        S (f ⟨x.val, antitone_intersectionStep P ha le_sup_left x.prop⟩).val := by rfl

/-- The kernel consists precisely of maps respecting all pairs in the cut
related by a single shift. -/
theorem mem_ker_intersectionStepDefect_iff (f : U →ₗ[R] V) :
    f ∈ ker (δ) ↔ ∀ x y : U, T x.val = y.val → (f y).val = S (f x).val := by
  rw [mem_ker, LinearMap.ext_iff]
  constructor
  · intro h x y e
    have hy : T x.val ∈ U := e.symm ▸ y.prop
    have hx : x.val ∈ D := (inf_comap_intersectionStep ha ht c).le ⟨x.prop, hy⟩
    have H := congrArg Subtype.val (h ⟨x.val, hx⟩)
    rw [coe_intersectionStepDefect_apply, LinearMap.zero_apply, coe_zero, sub_eq_zero] at H
    rw [← show (⟨T x.val, hy⟩ : U) = y from Subtype.ext e]
    exact H
  · intro h x
    apply Subtype.ext
    rw [coe_intersectionStepDefect_apply, LinearMap.zero_apply, coe_zero, sub_eq_zero]
    exact h _ _ rfl

end Submodule
