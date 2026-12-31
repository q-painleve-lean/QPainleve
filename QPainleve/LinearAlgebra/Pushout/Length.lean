/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pushout.Torsion
public import QPainleve.LinearAlgebra.Pushout.Subquotient
public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Length

/-!
# Length lost by gluing inside a common module

Gluing two copies of a module along a submodule gives two subquotients
of the same length as the kernel of the map to a common ambient module.
Taking images first makes both subquotients vanish. Over a ring, gluing
along a maximal ideal loses one unit of length in each subquotient.
If the ideal contains a nonzerodivisor, the lost kernel is the full torsion.
-/

public section

open Module Submodule

namespace LinearMap.Pushout

section

variable {R A M N B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] M) (g : A →ₗ[R] N)

local notation "L" => range (inl f g)
local notation "D" => range (inr f g)

/-- The left image modulo the intersection has the length of the left cokernel. -/
theorem length_subquotient_range_inl_inf :
    length R ((L).Subquotient ((L) ⊓ (D))) = length R (M ⧸ range f) :=
  (cokerEquivInlSubquotient f g).length_eq.symm

/-- The right image modulo the intersection has the length of the right cokernel. -/
theorem length_subquotient_range_inr_inf :
    length R ((D).Subquotient ((L) ⊓ (D))) = length R (N ⧸ range g) :=
  (cokerEquivInrSubquotient f g).length_eq.symm

/-- Composing the retraction with an embedding loses the length of the left cokernel. -/
theorem length_ker_lift_of_injective (b : M →ₗ[R] N) (h : b.comp f = g)
    (i : N →ₗ[R] B) (hi : Function.Injective i) :
    length R (ker (lift f g (i.comp b) i (by rw [comp_assoc, h]))) = length R (M ⧸ range f) := by
  rw [ker_lift_of_injective f g b h i hi, ← (cokerEquivKerRetract f g b h).length_eq]

end

section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (S : Submodule R M)

local notation "L" => range (inl S.subtype S.subtype)
local notation "D" => range (inr S.subtype S.subtype)
local notation "U" => (L) ⊓ (D)

/-- Both sides of the common submodule recover the length of the original
quotient. No finiteness assumption is needed. -/
theorem length_subquotient_range_inf_range_subtype :
    length R ((L).Subquotient (U)) = length R (M ⧸ S) ∧
    length R ((D).Subquotient (U)) = length R (M ⧸ S) := by
  rw [length_subquotient_range_inl_inf, length_subquotient_range_inr_inf, S.range_subtype]
  exact ⟨rfl, rfl⟩

/-- Length of the kernel of the comparison with any common embedding. -/
theorem length_ker_lift_subtype_of_injective (i : M →ₗ[R] N) (hi : Function.Injective i) :
    length R (ker (lift S.subtype S.subtype i i rfl)) = length R (M ⧸ S) := by
  refine (length_ker_lift_of_injective S.subtype S.subtype LinearMap.id rfl i hi).trans ?_
  rw [S.range_subtype]

/-- If the two images are taken before forming the subquotients, neither
of the two steps detects any length. -/
theorem length_subquotient_map_range_eq_zero (i : M →ₗ[R] N) :
    let a := lift S.subtype S.subtype i i rfl
    length R (((L).map a).Subquotient ((D).map a)) = 0 ∧
    length R (((D).map a).Subquotient ((L).map a)) = 0 := by
  dsimp only
  rw [map_lift_range_inl, map_lift_range_inr, and_self, length_eq_zero_iff,
    Submodule.Subquotient.subsingleton_iff]

end

section

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- For a torsion-free right module and torsion left cokernel, the latter accounts
for the entire torsion length of the pushout. -/
theorem length_torsion_eq_length_coker {A M N : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [IsTorsionFree R N]
    (f : A →ₗ[R] M) (g : A →ₗ[R] N) (b : M →ₗ[R] N) (h : b.comp f = g)
    (ht : IsTorsion R (M ⧸ range f)) :
    length R (torsion R (Pushout f g)) = length R (M ⧸ range f) :=
  (cokerEquivTorsion f g b h ht).length_eq.symm

local notation "W" => Pushout I.subtype I.subtype

/-- Gluing along an ideal containing a nonzerodivisor contributes the length
of the residue ring as torsion. -/
theorem length_torsion_eq_length_quotient {u : R} (hu : u ∈ I) (hr : u ∈ R⁰) :
    length R (torsion R (W)) = length R (R ⧸ I) := by
  refine (length_torsion_eq_length_coker I.subtype I.subtype LinearMap.id rfl ?_).trans ?_
  · rw [I.range_subtype]
    exact Ideal.isTorsion_quotient_of_mem hu hr
  · rw [I.range_subtype]

/-- Gluing along a maximal ideal containing a nonzerodivisor creates
one unit of torsion length. -/
theorem length_torsion_eq_one_of_isMaximal [I.IsMaximal] {u : R} (hu : u ∈ I) (hr : u ∈ R⁰) :
    length R (torsion R (W)) = 1 := by
  rw [length_torsion_eq_length_quotient I hu hr, Ideal.length_quotient_eq_one]

end

end LinearMap.Pushout
