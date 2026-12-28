/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Localizing a family of periods

For a period character on a lattice, invert all the binomials cutting out forbidden
values. This works for the universal character of the period torus and for its pullback
to the centre torus. In general the set of binomials is infinite.

The unit condition on arbitrary rings agrees with the pointwise condition on all geometric
fibres, including for nonreduced bases.
-/

public noncomputable section

namespace QPainleve.CharacterTorus.Period

open Multiplicative

variable {K : Type*} [AddCommGroup K] (d : K) (roots : Set K)

/-- The positive multiples of the null class and the translates of all roots. -/
def excluded : Set K :=
  {x | (∃ n : ℕ, 0 < n ∧ x = n • d) ∨ ∃ α ∈ roots, ∃ n : ℤ, x = α - n • d}

/-- Membership in the excluded locus is witnessed by a positive multiple or a root translate. -/
theorem mem_excluded {x : K} : x ∈ excluded d roots ↔
    (∃ n : ℕ, 0 < n ∧ x = n • d) ∨ ∃ α ∈ roots, ∃ n : ℤ, x = α - n • d := Iff.rfl

/-- Nonzero isotropic classes and roots of nonzero norm give distinct exponents. -/
theorem zero_notMem_excluded [Module.IsTorsionFree ℕ K] {d : K} {roots : Set K}
    (hd : d ≠ 0) (Q : QuadraticForm ℤ K) (hQ : Q d = 0)
    (hr : ∀ α ∈ roots, Q α ≠ 0) : 0 ∉ excluded d roots := by
  rintro (⟨n, hn, he⟩ | ⟨α, hα, n, he⟩)
  · exact smul_ne_zero hn.ne' hd he.symm
  · exact hr α hα (by rw [sub_eq_zero.mp he.symm, Q.map_smul, hQ, smul_zero])

universe u

section Conditions

variable {R : Type u} [Ring R] {A : Type*} [Ring A]
    (a : Multiplicative K →* Rˣ)

/-- The period binomial attached to an excluded exponent. -/
def binomial (x : K) : R := ↑(a (ofAdd x)) - 1

theorem binomial_def (x : K) : binomial a x = ↑(a (ofAdd x)) - 1 := (rfl)

@[simp]
theorem binomial_map (f : R →+* A) (x : K) :
    binomial ((Units.map (f : R →* A)).comp a) x = f (binomial a x) := by
  simp [binomial]

/-- Nonvanishing of a period binomial can be tested in the unit group. -/
theorem binomial_ne_zero_iff (x : K) : binomial a x ≠ 0 ↔ a (ofAdd x) ≠ 1 := by
  rw [binomial, sub_ne_zero, ← Units.val_one]
  exact not_congr Units.val_inj

/-- Over any test ring the period binomials must be units. -/
def Admissible : Prop := ∀ x ∈ excluded d roots, IsUnit (binomial a x)

theorem admissible_def :
    Admissible d roots a ↔ ∀ x ∈ excluded d roots, IsUnit (binomial a x) := Iff.rfl

variable {d roots a}

/-- Admissibility is stable under coefficient maps. -/
theorem Admissible.map (ha : Admissible d roots a) (f : R →+* A) :
    Admissible d roots ((Units.map (f : R →* A)).comp a) := by
  intro x hx
  rw [binomial_map]
  exact (ha x hx).map f

/-- The excluded translates invert exactly the root differences used in (G).
Dividing by a power of the normal period does not change the unit condition. -/
theorem isUnit_binomial_sub_iff (α : K) (n : ℤ) :
    IsUnit (binomial a (α - n • d)) ↔ IsUnit ((a (ofAdd α) : R) - ↑(a (ofAdd d) ^ n)) := by
  rw [← Units.isUnit_mul_units _ (a (ofAdd d) ^ n)]
  simp [binomial, sub_mul, div_eq_mul_inv, mul_assoc]

/-- Admissibility is equivalent to inverting the original two families of binomials. -/
theorem admissible_iff_isUnit_sub :
    Admissible d roots a ↔ (∀ n : ℕ, 0 < n → IsUnit ((a (ofAdd d) : R) ^ n - 1)) ∧
      ∀ α ∈ roots, ∀ n : ℤ, IsUnit ((a (ofAdd α) : R) - ↑(a (ofAdd d) ^ n)) := by
  have hp (n : ℕ) : binomial a (n • d) = (a (ofAdd d) : R) ^ n - 1 := by simp [binomial]
  constructor
  · intro h
    exact ⟨fun n hn ↦ hp n ▸ h _ (.inl ⟨n, hn, rfl⟩),
      fun α hα n ↦ (isUnit_binomial_sub_iff α n).mp (h _ (.inr ⟨α, hα, n, rfl⟩))⟩
  · rintro ⟨hq, hr⟩ _ (⟨n, hn, rfl⟩ | ⟨α, hα, n, rfl⟩)
    · rw [hp]
      exact hq n hn
    · exact (isUnit_binomial_sub_iff α n).mpr (hr α hα n)

/-- Admissibility is unchanged by a map of exponents that preserves the periods.
Only the values at the distinguished exponent and the roots enter the criterion. -/
theorem admissible_image_iff {K' : Type*} [AddCommGroup K']
    {f : K → K'} {b : Multiplicative K' →* Rˣ}
    (h : ∀ x, b (ofAdd (f x)) = a (ofAdd x)) :
    Admissible (f d) (f '' roots) b ↔ Admissible d roots a := by
  simp only [admissible_iff_isUnit_sub, Set.forall_mem_image, h]

/-- On a division ring, admissibility says that the normal period has infinite order and no
root period belongs to the subgroup it generates. -/
theorem admissible_iff {F : Type*} [DivisionRing F] (a : Multiplicative K →* Fˣ) :
    Admissible d roots a ↔ ¬ IsOfFinOrder (a (ofAdd d)) ∧
      ∀ α ∈ roots, a (ofAdd α) ∉ Subgroup.zpowers (a (ofAdd d)) := by
  rw [admissible_iff_isUnit_sub]
  simp only [isUnit_iff_ne_zero, sub_ne_zero, ← Units.val_pow_eq_pow_val, ne_eq,
    Units.val_eq_one, Units.val_inj, isOfFinOrder_iff_pow_eq_one, Subgroup.mem_zpowers_iff,
    not_exists, not_and]
  simp only [ne_comm]

/-- An injective field-valued period avoids precisely the excluded
characters whose exponents are nonzero. -/
theorem admissible_iff_zero_notMem_excluded {F : Type*} [DivisionRing F]
    {a : Multiplicative K →* Fˣ} (ha : Function.Injective a) (d : K) (roots : Set K) :
    Admissible d roots a ↔ 0 ∉ excluded d roots := by
  simp only [admissible_def, isUnit_iff_ne_zero, binomial_ne_zero_iff, ne_eq,
    ← map_one a, ha.eq_iff, ofAdd_eq_one]
  exact ⟨fun h hz ↦ h 0 hz rfl, fun h x hx he ↦ h (he ▸ hx)⟩

variable (d roots a)

/-- The multiplicative system for the infinite family of period conditions. -/
def denominators : Submonoid R :=
  Submonoid.closure (binomial a '' excluded d roots)

theorem denominators_def : denominators d roots a =
    Submonoid.closure (binomial a '' excluded d roots) := (rfl)

/-- A ring homomorphism transports the entire multiplicative system of a character. -/
theorem denominators_map (f : R →+* A) :
    Submonoid.map f (denominators d roots a) =
      denominators d roots ((Units.map (f : R →* A)).comp a) := by
  rw [denominators_def, denominators_def, MonoidHom.map_mclosure, Set.image_image]
  simp only [binomial_map]

/-- Each excluded binomial belongs to the multiplicative system. -/
theorem binomial_mem_denominators {x : K} (hx : x ∈ excluded d roots) :
    binomial a x ∈ denominators d roots a :=
  Submonoid.subset_closure ⟨x, hx, rfl⟩

variable {d roots a}

/-- The localization only inverts nonzero elements for an injective family with no
zero exponent among the exclusions. -/
theorem denominators_le_nonZeroDivisors [IsDomain R]
    (ha : Function.Injective a) (h : 0 ∉ excluded d roots) :
    denominators d roots a ≤ nonZeroDivisors R := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero, binomial_ne_zero_iff, ← map_one a]
  exact fun he ↦ h ((ofAdd.injective (ha he) : x = 0) ▸ hx)

/-- Inverting all period binomials amounts to admissibility after specialization. -/
theorem admissible_iff_isUnit (f : R →+* A) :
    Admissible d roots ((Units.map (f : R →* A)).comp a) ↔
      ∀ y : denominators d roots a, IsUnit (f y) := by
  simp only [Admissible, binomial_map]
  constructor
  · intro h y
    have hl : denominators d roots a ≤ (IsUnit.submonoid A).comap f.toMonoidHom := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    exact hl y.property
  · exact fun h _ hx ↦ h ⟨_, binomial_mem_denominators d roots a hx⟩

variable {r s : Set K}

/-- Forget only the exclusions not required by the smaller set. -/
theorem Admissible.mono (ha : Admissible d s a) (h : r ⊆ s) : Admissible d r a := by
  rw [admissible_iff_isUnit_sub] at ha ⊢
  exact ⟨ha.1, fun α hα ↦ ha.2 α (h hα)⟩

/-- Without root exclusions the normal period still has infinite order in
every geometric fibre. -/
theorem admissible_empty_iff :
    Admissible d ∅ a ↔ ∀ n : ℕ, 0 < n → IsUnit ((a (ofAdd d) : R) ^ n - 1) := by
  simp [admissible_iff_isUnit_sub]

/-- Passing between two sets of exclusions only tests the new roots. -/
theorem admissible_iff_of_additional_roots (ha : Admissible d r a) :
    Admissible d s a ↔
      ∀ α ∈ s \ r, ∀ n : ℤ, IsUnit ((a (ofAdd α) : R) - ↑(a (ofAdd d) ^ n)) := by
  rw [admissible_iff_isUnit_sub] at ha ⊢
  refine ⟨fun hs α hα ↦ hs.2 α hα.1, fun hr ↦ ⟨ha.1, fun α hα ↦ ?_⟩⟩
  by_cases hm : α ∈ r
  · exact ha.2 α hm
  · exact hr α ⟨hα, hm⟩

end Conditions

variable {R : Type u} [CommRing R] {A : Type*} [CommRing A] {d roots} {a : Multiplicative K →* Rˣ}

/-- A ring-valued period is admissible exactly when every geometric point satisfies (G).
An algebraic closure of each residue field suffices. -/
theorem admissible_iff_geometric :
    Admissible d roots a ↔ ∀ (F : Type u) [Field F] [IsAlgClosed F] (f : R →+* F),
      Admissible d roots ((Units.map (f : R →* F)).comp a) := by
  refine ⟨fun h _ _ _ f ↦ h.map f, fun h x hx ↦ ?_⟩
  by_contra hn
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
  let := Ideal.Quotient.field m
  let F := AlgebraicClosure (R ⧸ m)
  let f := (algebraMap (R ⧸ m) F).comp (Ideal.Quotient.mk m)
  have he := h F f x hx
  rw [binomial_map, isUnit_iff_ne_zero] at he
  exact he (by simp [f, Ideal.Quotient.eq_zero_iff_mem.mpr hmem])

variable (d roots a)

/-- The localized coordinate algebra. -/
abbrev Coord := Localization (denominators d roots a)

variable {d roots a}

/-- Injective period families with no zero exponent preserve normal domains. -/
theorem coord_normal [IsDomain R] [IsIntegrallyClosed R]
    (ha : Function.Injective a) (h : 0 ∉ excluded d roots) :
    IsDomain (Coord d roots a) ∧ IsIntegrallyClosed (Coord d roots a) :=
  have hs := denominators_le_nonZeroDivisors ha h
  ⟨IsLocalization.isDomain_localization hs, isIntegrallyClosed_of_isLocalization _ _ hs⟩

/-- The tautological period on the localization satisfies the unit conditions. -/
theorem admissible_algebraMap :
    Admissible d roots ((Units.map
      (algebraMap R (Coord d roots a) : R →* Coord d roots a)).comp a) :=
  (admissible_iff_isUnit _).mpr (IsLocalization.map_units _)

variable {k : Type*} [CommSemiring k] [Algebra k R] [Algebra k A]

/-- The localization represents exactly those specializations with admissible period. -/
def algHomEquiv (k : Type*) [CommSemiring k] [Algebra k R] [Algebra k A]
    (d : K) (roots : Set K) (a : Multiplicative K →* Rˣ) :
    (Coord d roots a →ₐ[k] A) ≃
      {f : R →ₐ[k] A // Admissible d roots ((Units.map (f : R →* A)).comp a)} where
  toFun f := ⟨f.comp (Algebra.algHom k R _),
    (admissible_iff_isUnit _).mpr (IsLocalization.isUnit_comp _ f.toRingHom)⟩
  invFun f := IsLocalization.liftAlgHom (f := f.val)
    ((admissible_iff_isUnit _).mp f.property)
  left_inv f := by
    apply IsLocalization.algHom_ext (denominators d roots a)
    exact AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x
  right_inv f := Subtype.ext (AlgHom.ext fun x ↦ IsLocalization.lift_eq _ x)

@[simp]
theorem algHomEquiv_apply (f : Coord d roots a →ₐ[k] A) (x : R) :
    (algHomEquiv k d roots a f).val x = f (algebraMap R _ x) := (rfl)

@[simp]
theorem algHomEquiv_symm_algebraMap
    (f : {f : R →ₐ[k] A // Admissible d roots ((Units.map (f : R →* A)).comp a)}) (x : R) :
    (algHomEquiv k d roots a).symm f (algebraMap R _ x) = f.val x := by
  rw [← algHomEquiv_apply, Equiv.apply_symm_apply]

end QPainleve.CharacterTorus.Period
