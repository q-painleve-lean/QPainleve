/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Vanishing
public import QPainleve.LinearAlgebra.Quotient.Subquotient
import QPainleve.LinearAlgebra.End.TwistedCommute
import QPainleve.Algebra.Ring.Units

/-!
# Coefficients at a finite orbit

Transport by powers of F to a single quotient at the chosen center. The
coefficient at site l is the origin coefficient applied to F^l, so an
input F x uses site l+1 of x. The signed degree reindexes these sites.
-/

public section

namespace QPainleve.FiniteOrbit

open LinearMap

/-- Site l contributes degree (a−1)/2 − a l. -/
def degreeEquiv (a : ℤ) (_ha : a = 1 ∨ a = -1) : ℤ ≃ ℤ :=
  if a = 1 then Equiv.neg ℤ else Equiv.subRight 1

variable {a : ℤ} (ha : a = 1 ∨ a = -1)

@[simp] theorem degreeEquiv_apply (l : ℤ) :
    degreeEquiv a ha l = (a - 1) / 2 - a * l := by
  rcases ha with rfl | rfl <;> simp [degreeEquiv]
  omega

@[simp] theorem degreeEquiv_symm_apply (n : ℤ) :
    (degreeEquiv a ha).symm n = (1 - a) / 2 - a * n := by
  rcases ha with rfl | rfl <;> simp [degreeEquiv]
  omega

/-- The large lattice is selected on opposite sides of the edge in the
two signs. The boundary sites differ by one. -/
theorem le_degreeEquiv_iff (s l : ℤ) :
    s ≤ degreeEquiv a ha l ↔ if a = 1 then l ≤ -s else s < l := by
  rcases ha with rfl | rfl <;> simp <;> omega

section Transport

variable {R M V : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid V] [Module R V]
  (F : M ≃ₗ[R] M) (E : M →ₗ[R] V)

/-- The coefficient of degree n obtained by transport to the origin. -/
noncomputable def coefficient (n : ℤ) : M →ₗ[R] V :=
  E ∘ₗ (F ^ (degreeEquiv a ha).symm n).toLinearMap

theorem coefficient_def (n : ℤ) :
    coefficient ha F E n = E ∘ₗ (F ^ (degreeEquiv a ha).symm n).toLinearMap := by rfl

@[simp↓] theorem coefficient_degree (l : ℤ) (x : M) :
    coefficient ha F E (degreeEquiv a ha l) x = E ((F ^ l) x) := by
  simp only [coefficient_def, Equiv.symm_apply_apply, comp_apply, LinearEquiv.coe_toLinearMap]

/-- At every site below the requested degree the transported value must
lie in the kernel of the origin coefficient. -/
theorem mem_step_iff (s : ℤ) (x : M) :
    x ∈ vanishingStep (coefficient ha F E) s ↔
      ∀ l, degreeEquiv a ha l < s → E ((F ^ l) x) = 0 := by
  rw [mem_vanishingStep, (degreeEquiv a ha).surjective.forall]
  simp only [coefficient_degree]

@[simp] theorem coefficient_apply_F (n : ℤ) (x : M) :
    coefficient ha F E n (F x) = coefficient ha F E (n - a) x := by
  have he : (degreeEquiv a ha).symm (n - a) = (degreeEquiv a ha).symm n + 1 := by
    rcases ha with rfl | rfl <;> simp <;> omega
  simp only [coefficient, comp_apply, LinearEquiv.coe_toLinearMap, he,
    zpow_add_one, mul_apply_eq_comp]

/-- The orbit shift has degree a, with equality of steps. -/
@[simp] theorem map_F_step (s : ℤ) :
    (vanishingStep (coefficient ha F E) s).map F.toLinearMap =
      vanishingStep (coefficient ha F E) (s + a) := by
  apply map_vanishingStep_shift
  simp

/-- Separation is precisely joint detection by all transported origin values. -/
theorem separated_iff :
    ⨅ n, vanishingStep (coefficient ha F E) n = ⊥ ↔
      ∀ x, (∀ l : ℤ, E ((F ^ l) x) = 0) → x = 0 := by
  rw [iInf_vanishingStep, Submodule.eq_bot_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Submodule.mem_iInf, mem_ker]
  rw [(degreeEquiv a ha).surjective.forall]
  simp only [coefficient_degree]

end Transport

section Coordinate

variable {R M V : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V]
    {F : M ≃ₗ[R] M} {E : M →ₗ[R] V} {q : Rˣ}

/-- In degree n the X-eigenvalue has the signed site exponent. The
endomorphism and origin eigenvalue need not be invertible. -/
theorem coefficient_apply_X {X : M →ₗ[R] M} {ξ : R}
    (hw : ∀ x, F (X x) = (q : R) • X (F x))
    (he : ∀ x, E (X x) = ξ • E x) (n : ℤ) (x : M) :
    coefficient ha F E n (X x) =
      (↑(q ^ ((1 - a) / 2 - a * n)) * ξ : R) • coefficient ha F E n x := by
  rw [coefficient_def, comp_apply, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.zpow_apply_eq_smul_of_apply_eq_smul hw, map_smul, he,
    degreeEquiv_symm_apply, mul_smul]

variable {X : M ≃ₗ[R] M} {ξ : Rˣ}
    (hw : ∀ x, F (X x) = (q : R) • X (F x))
    (he : ∀ x, E (X x) = (ξ : R) • E x)

include hw he

/-- X preserves every step since the orbit values are units. -/
theorem map_X_step (s : ℤ) :
    (vanishingStep (coefficient ha F E) s).map X.toLinearMap =
      vanishingStep (coefficient ha F E) s := by
  simpa only [add_zero] using map_vanishingStep_shift (coefficient ha F E)
    (T := X) (b := 0) (fun n x ↦ by
      rw [sub_zero]
      erw [coefficient_apply_X (X := X.toLinearMap) ha hw he]
      exact ((q ^ ((1 - a) / 2 - a * n) * ξ).isUnit.smul_eq_zero
        (x := coefficient ha F E n x))) s

end Coordinate

section Center

variable {R M V : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V]
    {F : M ≃ₗ[R] M} {E : M →ₗ[R] V} {X : M ≃ₗ[R] M} {q ξ : Rˣ}
    (hw : ∀ x, F (X x) = (q : R) • X (F x))
    (he : ∀ x, E (X x) = (ξ : R) • E x)

/-- The signed center endomorphism. -/
noncomputable def center (a : ℤ) (q : Rˣ) (X : M ≃ₗ[R] M) : Module.End R M :=
  if a = 1 then X.symm.toLinearMap else (↑q⁻¹ : R) • X.toLinearMap

theorem center_apply (a : ℤ) (q : Rˣ) (X : M ≃ₗ[R] M) (x : M) :
    center a q X x = if a = 1 then X.symm x else (↑q⁻¹ : R) • X x := by
  unfold center
  split <;> rfl

include hw he

/-- The signed center operator is X⁻¹ for a positive label and q⁻¹ X
for a negative one. Its degree-n eigenvalue is qⁿ t when ξ = t^(-a). -/
theorem coefficient_apply_center {t : Rˣ} (ht : ξ = t ^ (-a)) (n : ℤ) (x : M) :
    coefficient ha F E n (center a q X x) =
      (↑(q ^ n * t) : R) • coefficient ha F E n x := by
  rw [center_apply]
  rcases ha with rfl | rfl
  · have h := coefficient_apply_X (X := X.toLinearMap) (a := 1) (.inl rfl) hw he n (X.symm x)
    rw [LinearEquiv.coe_toLinearMap, X.apply_symm_apply] at h
    rw [ite_eq_left rfl, h, smul_smul, ← Units.val_mul, ht]
    simp only [Units.val_mul, sub_self, Int.zero_ediv, one_mul, zero_sub, zpow_neg,
      Int.reduceNeg, zpow_ofNat, pow_one]
    rw [mul_assoc, mul_left_comm (↑t : R), Units.mul_inv, mul_one, Units.mul_inv, one_smul]
  · rw [ite_eq_right (by decide), map_smul]
    erw [coefficient_apply_X (X := X.toLinearMap) (a := -1) (.inr rfl) hw he, smul_smul,
      ← Units.val_mul, ht]
    simp [zpow_add, mul_assoc]

end Center

/-- For the origin quotient of the sum lattice by the intersection lattice,
the degree condition selects the large lattice at and above the cutoff,
and the small lattice strictly below it. -/
theorem mem_step_quotient_iff {R M V : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup V] [Module R V] (L₀ L₁ : Submodule R V) (g : M →ₗ[R] ↥(L₀ ⊔ L₁))
    (F : M ≃ₗ[R] M) (s : ℤ) (x : M) :
    x ∈ vanishingStep (coefficient ha F
      (((L₀ ⊓ L₁).comap (L₀ ⊔ L₁).subtype).mkQ ∘ₗ g)) s ↔
      ∀ l : ℤ, (g ((F ^ l) x) : V) ∈
        if s ≤ degreeEquiv a ha l then L₀ ⊔ L₁ else L₀ ⊓ L₁ := by
  rw [mem_step_iff]
  refine forall_congr' fun l ↦ ?_
  split
  · next h => exact iff_of_true (fun h' ↦ (h.not_gt h').elim) (g _).property
  · next h =>
      rw [imp_iff_right (lt_of_not_ge h), comp_apply]
      exact Submodule.Subquotient.mk_eq_zero_iff _

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V]
    {F : M ≃ₗ[R] M} {E : M →ₗ[R] V} {X : M →ₗ[R] M} {q ξ : Rˣ}
    (hw : ∀ x, F (X x) = (q : R) • X (F x))
    (he : ∀ x, E (X x) = (ξ : R) • E x)
    (hex : ⨆ n, vanishingStep (coefficient ha F E) n = ⊤)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

include hex hq

section Grades

include hw he

/-- If the q-powers are separated, every origin value can be attained at
any specified degree with all earlier coefficients zero. -/
theorem range_coefficient_step (s : ℤ) :
    range ((coefficient ha F E s).domRestrict (vanishingStep (coefficient ha F E) s)) =
      range E := by
  have hu (i : ℤ) (hi : i < s) :
      IsUnit ((↑(q ^ ((1 - a) / 2 - a * s)) : R) * ξ - ↑(q ^ ((1 - a) / 2 - a * i)) * ξ) := by
    rw [← sub_mul]
    refine IsUnit.mul ?_ ξ.isUnit
    rcases ha with rfl | rfl
    · rw [← IsUnit.neg_iff, neg_sub]
      exact Units.isUnit_zpow_sub_zpow_of_lt hq _ _ (by omega)
    exact Units.isUnit_zpow_sub_zpow_of_lt hq _ _ (by omega)
  rw [range_domRestrict_vanishingStep hex s (fun n _ ↦ coefficient_apply_X ha hw he n) hu]
  rw [coefficient_def, range_comp_of_range_eq_top _ (range_eq_top.mpr (LinearEquiv.surjective _))]

/-- All vertical grades identify with the image of the one origin coefficient. -/
noncomputable def gradeEquivRange (s : ℤ) :
    (vanishingStep (coefficient ha F E) s).Subquotient
      (vanishingStep (coefficient ha F E) (s + 1)) ≃ₗ[R] range E :=
  (vanishingGradeEquiv _ _).trans
    (LinearEquiv.ofEq _ _ (range_coefficient_step ha hw he hex hq s))

@[simp] theorem gradeEquivRange_mk (s : ℤ)
    (x : vanishingStep (coefficient ha F E) s) :
    (gradeEquivRange ha hw he hex hq s (Submodule.Quotient.mk x)).val =
      coefficient ha F E s x := by
  exact vanishingGradeEquiv_mk _ _ _

end Grades

section Canonical

variable {X : M ≃ₗ[R] M} {t : Rˣ}
    (hwX : ∀ x, F (X x) = (q : R) • X (F x))
    (heX : ∀ x, E (X x) = (ξ : R) • E x) (ht : ξ = t ^ (-a))

include ht

/-- After identifying the grade with the origin image, the center-equivariant
coefficient of an arbitrary section is precisely its transported value. -/
theorem gradeEquivRange_filtrationCoeff (s : ℤ)
    (hu : ∀ i < s, IsUnit ((↑(q ^ s * t) : R) - ↑(q ^ i * t))) (x : M) :
    (gradeEquivRange (X := X.toLinearMap) ha hwX heX hex hq s
      (Module.End.filtrationCoeff (antitone_vanishingStep (coefficient ha F E)) hex
        (fun _ _ ↦ sub_smul_mem_vanishingStep
          (fun i _ ↦ coefficient_apply_center ha hwX heX ht i)) hu x)).val =
        coefficient ha F E s x :=
  vanishingGradeEquiv_filtrationCoeff hex s
    (fun i _ ↦ coefficient_apply_center ha hwX heX ht i) hu x

end Canonical

end QPainleve.FiniteOrbit
