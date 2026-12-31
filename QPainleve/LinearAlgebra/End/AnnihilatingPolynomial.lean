/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import QPainleve.Algebra.BigOperators.Finset.Divisibility

/-!
# Detecting the full multiplicity of a split annihilating polynomial

Once a product of linear factors sends a set into a stable submodule,
its minimality can be tested after omitting just one factor at a time.
The tests involve all scalar multiples, so they also work over nonreduced
rings and when the roots coincide.
-/

public section

open Polynomial Finset

namespace Module.End

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (D : Module.End R M) {P : Set M} {Q : Submodule R M}

/-- Multiples of an annihilating polynomial still vanish modulo a stable
submodule. The source set need not be invariant. -/
theorem mapsTo_aeval_of_dvd (hq : Q ≤ Q.comap D) {p r : R[X]}
    (hp : Set.MapsTo (aeval D p) P Q) (h : p ∣ r) :
    Set.MapsTo (aeval D r) P Q := by
  obtain ⟨b, rfl⟩ := h
  rw [mul_comm, map_mul]
  exact fun _ hx ↦ aeval_apply_smul_mem_of_le_comap (hp hx) b D hq

/-- To clear a map into a stable image, test on that image modulo
its intersection with the desired target. -/
theorem mapsTo_aeval_comp_iff {N : Type*} [AddCommMonoid N] [Module R N]
    {U : Submodule R N} {f : N →ₗ[R] M} (h : U.map f ≤ (U.map f).comap D)
    (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ f) U Q ↔ Set.MapsTo (aeval D p) (U.map f) (Q ⊓ U.map f) := by
  have hm : Set.MapsTo (aeval D p) (U.map f) (U.map f) :=
    fun _ hx ↦ aeval_apply_smul_mem_of_le_comap hx p D h
  rw [Set.mapsTo_inter, and_iff_left hm]
  exact (Set.mapsTo_image_iff (f := aeval D p) (g := f)).symm

end Semiring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (D : Module.End R M) {P : Set M} {Q : Submodule R M}

/-- A split annihilator generates all annihilating polynomials if and
only if no complementary product can be killed by a nonzero scalar.
This detects repeated factors without any separation hypothesis. -/
theorem forall_mapsTo_aeval_iff_prod_dvd_iff {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {c : ι → R} (hq : Q ≤ Q.comap D)
    (h : Set.MapsTo (aeval D (∏ i ∈ s, (X - C (c i)))) P Q) :
    (∀ p : R[X], Set.MapsTo (aeval D p) P Q ↔ (∏ i ∈ s, (X - C (c i))) ∣ p) ↔
      ∀ i ∈ s, ∀ a : R, (∀ x ∈ P,
        a • aeval D (∏ j ∈ s.erase i, (X - C (c j))) x ∈ Q) → a = 0 := by
  let f (i : ι) := X - C (c i)
  have he (t : Finset ι) (a : R) :
      Set.MapsTo (aeval D ((∏ j ∈ t, f j) * C a)) P Q ↔
        ∀ x ∈ P, a • aeval D (∏ j ∈ t, f j) x ∈ Q := by
    rw [mul_comm, map_mul, aeval_C]
    rfl
  constructor
  · intro hm i hi a ha
    have hd := (hm _).mp ((he (s.erase i) a).mpr ha)
    rw [← prod_erase_mul s f hi] at hd
    have hr := (monic_prod_of_monic (s.erase i) f (fun j _ ↦ monic_X_sub_C _)).isRegular
    simpa [IsRoot] using dvd_iff_isRoot.mp (hr.left.dvd_cancel_left.mp hd)
  · intro ht p
    refine ⟨fun hp ↦ s.prod_dvd_of_dvd_prod_erase_mul fun i hi b hb ↦ ?_,
      D.mapsTo_aeval_of_dvd hq h⟩
    apply dvd_iff_isRoot.mpr
    apply ht i hi
    apply (he _ _).mp
    have hd : (∏ j ∈ s, f j) ∣ (∏ j ∈ s.erase i, f j) * (b - C (b.eval (c i))) := by
      rw [← prod_erase_mul s f hi]
      exact mul_dvd_mul_left _ X_sub_C_dvd_sub_C_eval
    have h₁ := D.mapsTo_aeval_of_dvd hq hp hb
    have h₂ := D.mapsTo_aeval_of_dvd hq h hd
    intro x hx
    simpa only [SetLike.mem_coe, f, mul_sub, map_sub, LinearMap.sub_apply, sub_sub_cancel] using
      Q.sub_mem (h₁ hx) (h₂ hx)

end Module.End
