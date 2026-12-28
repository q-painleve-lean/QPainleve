/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Subquotient

/-! # Independence of two horizontal projections of unequal slope

Let f and g project a common invariant module to two slope factors.
There is a canonical horizontal map from the image of f to the second
factor modulo g(ker f). Its vanishing says exactly that every value
of g can already be realized on the kernel of f.
-/

public section

open scoped LaurentSeries PowerSeries
open Function Submodule LinearMap

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {M N D : Type*}
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R⟦X⟧ N] [Module R⸨X⸩ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    [AddCommGroup D] [Module R⸨X⸩ D]
    {F : M → M} {G : N →+ N} {A : D → D} {s t : ℚ}

/-- Given two horizontal projections to unequal slopes, one can kill the
first coordinate without changing the second. The operator on the source
need only be surjective. -/
theorem map_ker_eq_range (hF : HasLatticeSlope R F s) (hG : HasLatticeSlope R G t)
    (hne : s ≠ t) (hi : Injective F) (hj : Injective G) (hs : Surjective A)
    {f : D →ₗ[R⸨X⸩] M} {g : D →ₗ[R⸨X⸩] N} (hf : Semiconj f A F) (hg : Semiconj g A G) :
    (ker f).map g = range g := by
  let U := range f
  let V := (ker f).map g
  let B : U → U := fun x ↦ ⟨F x, hf.mapsTo_range x.property⟩
  have hb (x : D) : B (f.rangeRestrict x) = f.rangeRestrict (A x) :=
    Subtype.ext (hf x).symm
  have hB : Surjective B := by
    intro x
    obtain ⟨y, rfl⟩ := f.surjective_rangeRestrict x
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨_, hb z⟩
  have hU := hF.of_injective (f := U.subtype) U.subtype_injective
    (show Semiconj U.subtype B F from fun _ ↦ rfl) hB hi
  have hV : V.toAddSubgroup.comap G = V.toAddSubgroup := by
    ext x
    change G x ∈ (ker f).map g ↔ x ∈ (ker f).map g
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨z, hz⟩ := hs (y + A 0)
      refine ⟨z, mem_ker.mpr (hi ?_), hj ?_⟩
      · rw [← hf z, hz, map_add, mem_ker.mp hy, zero_add, hf 0, map_zero]
      · rw [← hg z, hz, map_add, he, hg 0, map_zero, map_zero, add_zero]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨A y - A 0, mem_ker.mpr ?_, ?_⟩
      · rw [map_sub, hf y, hf 0, mem_ker.mp hy, map_zero, sub_self]
      · rw [map_sub, hg y, hg 0, map_zero, map_zero, sub_zero]
  let C : (N ⧸ V) → N ⧸ V := QuotientAddGroup.map V.toAddSubgroup V.toAddSubgroup G hV.ge
  have hc : Injective C := (QuotientAddGroup.map_injective_iff _ _ _ hV.ge).mpr hV.le
  have hC := hG.of_surjective V.mkQ_surjective (show Semiconj V.mkQ G C from fun _ ↦ rfl)
  let p := V.mkQ ∘ₗ g
  have hk : ker f.rangeRestrict ≤ ker p := by
    intro x hx
    exact mem_ker.mpr (Quotient.mk_eq_zero V |>.mpr
      ⟨x, mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hx)), rfl⟩)
  let d := liftOfSurjective f.surjective_rangeRestrict ⟨p, hk⟩
  have hd (x : D) : d (f.rangeRestrict x) = p x := equivOfSurjective_apply _ _
  have he : Semiconj d B C := by
    intro x
    obtain ⟨y, rfl⟩ := f.surjective_rangeRestrict x
    rw [hb, hd, hd]
    change V.mkQ (g (A y)) = V.mkQ (G (g y))
    rw [hg y]
  have hz := hU.eq_zero_of_ne hC hc he hne
  refine le_antisymm (map_le_range) ?_
  rintro _ ⟨x, rfl⟩
  apply (Quotient.mk_eq_zero V).mp
  change p x = 0
  rw [← hd, hz, LinearMap.zero_apply]

end QPainleve.LaurentSeries.HasLatticeSlope
