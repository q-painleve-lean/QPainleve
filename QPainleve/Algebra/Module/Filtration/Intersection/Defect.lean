/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection.Basic

/-!
# The intertwining equation between two simultaneous cuts

To test a partial shift, tighten the source cut so that both arguments
are defined, and relax the target cut so that both values can be compared.
The resulting equation takes values in a Hom between intersections.
-/

public noncomputable section

open LinearMap Submodule

namespace QPainleve

variable {ι R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    {T : Module.End R M} {S : Module.End R N} {b : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (ha' : ∀ i, Antitone (Q i))
    (ht : ∀ i n, (P i n).comap T = P i (n - b i))
    (hs : ∀ i n, (Q i n).map S ≤ Q i (n + b i))
    (c d : ι → ℤ)

local notation "U" => intersectionStep P c
local notation "V" => intersectionStep Q d
local notation "D" => intersectionStep P (c ⊔ (c - b))
local notation "W" => intersectionStep Q (d ⊓ (d + b))

/-- The difference between applying the map before and after the shift. -/
def intersectionStepDefect : (U →ₗ[R] V) →ₗ[R] D →ₗ[R] W :=
  (compRight R (inclusion (antitone_intersectionStep Q ha' (inf_le_left : d ⊓ (d + b) ≤ d)))).comp
    (lcomp R V (T.restrict (show D ≤ (U).comap T from
      (inf_comap_intersectionStep ha ht c).ge.trans inf_le_right))) -
  (compRight R (S.restrict (show V ≤ (W).comap S from map_le_iff_le_comap.mp <|
    ((le_intersectionStep_iff Q).mpr fun i ↦
      (map_mono (intersectionStep_le Q i)).trans (hs i _)).trans
      (antitone_intersectionStep Q ha' (inf_le_right : d ⊓ (d + b) ≤ d + b))))).comp
    (lcomp R V (inclusion (antitone_intersectionStep P ha (le_sup_left : c ≤ c ⊔ (c - b)))))

local notation "δ" => intersectionStepDefect ha ha' ht hs c d

/-- The intertwining defect as the difference of pre- and postcomposition with
the restricted shifts and inclusions. -/
theorem intersectionStepDefect_def :
    δ =
      (compRight R (inclusion
        (antitone_intersectionStep Q ha' (inf_le_left : d ⊓ (d + b) ≤ d)))).comp
        (lcomp R V (T.restrict (show D ≤ (U).comap T from
          (inf_comap_intersectionStep ha ht c).ge.trans inf_le_right))) -
      (compRight R (S.restrict (show V ≤ (W).comap S from map_le_iff_le_comap.mp <|
        ((le_intersectionStep_iff Q).mpr fun i ↦
          (map_mono (intersectionStep_le Q i)).trans (hs i _)).trans
          (antitone_intersectionStep Q ha' (inf_le_right : d ⊓ (d + b) ≤ d + b))))).comp
        (lcomp R V (inclusion
          (antitone_intersectionStep P ha (le_sup_left : c ≤ c ⊔ (c - b))))) := by
  rfl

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

end QPainleve
