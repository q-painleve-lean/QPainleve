/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Vanishing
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
@[expose] def degreeEquiv (a : ℤ) (ha : a = 1 ∨ a = -1) : ℤ ≃ ℤ where
  toFun l := (a - 1) / 2 - a * l
  invFun n := (1 - a) / 2 - a * n
  left_inv l := by rcases ha with rfl | rfl <;> simp
  right_inv n := by rcases ha with rfl | rfl <;> simp

variable {a : ℤ} (ha : a = 1 ∨ a = -1)

/-- The large lattice is selected on opposite sides of the edge in the
two signs. The boundary sites differ by one. -/
theorem le_degreeEquiv_iff (s l : ℤ) :
    s ≤ degreeEquiv a ha l ↔ if a = 1 then l ≤ -s else s < l := by
  rcases ha with rfl | rfl <;> simp [degreeEquiv] <;> omega

section Transport

variable {R M V : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid V] [Module R V]
  (F : M ≃ₗ[R] M) (E : M →ₗ[R] V)

/-- The coefficient of degree n obtained by transport to the origin. -/
noncomputable def coefficient (n : ℤ) : M →ₗ[R] V :=
  E ∘ₗ (F ^ (degreeEquiv a ha).symm n).toLinearMap

@[simp] theorem coefficient_degree (l : ℤ) (x : M) :
    coefficient ha F E (degreeEquiv a ha l) x = E ((F ^ l) x) := by
  simp [coefficient]

/-- At every site below the requested degree the transported value must
lie in the kernel of the origin coefficient. -/
theorem mem_step_iff (s : ℤ) (x : M) :
    x ∈ vanishingStep (coefficient ha F E) s ↔
      ∀ l, degreeEquiv a ha l < s → E ((F ^ l) x) = 0 := by
  rw [mem_vanishingStep, (degreeEquiv a ha).surjective.forall]
  simp only [coefficient_degree]

theorem coefficient_apply_F (n : ℤ) (x : M) :
    coefficient ha F E n (F x) = coefficient ha F E (n - a) x := by
  have he : (degreeEquiv a ha).symm (n - a) = (degreeEquiv a ha).symm n + 1 := by
    rcases ha with rfl | rfl <;> simp [degreeEquiv] <;> omega
  simp only [coefficient, comp_apply, LinearEquiv.coe_toLinearMap, he,
    zpow_add_one, mul_apply_eq_comp]

/-- The orbit shift has degree a, with equality of steps. -/
theorem map_F_step (s : ℤ) :
    (vanishingStep (coefficient ha F E) s).map F.toLinearMap =
      vanishingStep (coefficient ha F E) (s + a) := by
  ext y
  obtain ⟨x, rfl⟩ := F.surjective y
  rw [Submodule.mem_map_equiv, F.symm_apply_apply]
  exact (mem_vanishingStep_shift _ (T := F.toLinearMap)
    (fun n z ↦ by rw [LinearEquiv.coe_toLinearMap, coefficient_apply_F]) s x).symm

/-- Finite support on the orbit gives exhaustivity. -/
theorem exhaustive (h : ∀ x, (Function.support fun l : ℤ ↦ E ((F ^ l) x)).Finite) :
    ⨆ n, vanishingStep (coefficient ha F E) n = ⊤ := by
  apply (iSup_vanishingStep_eq_top_iff _).mpr
  intro x
  apply Set.Finite.bddBelow
  refine ((h x).image (degreeEquiv a ha)).subset ?_
  intro n hn
  obtain ⟨l, rfl⟩ := (degreeEquiv a ha).surjective n
  exact ⟨l, by simpa [Function.mem_support] using hn, rfl⟩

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

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]
  {F : M ≃ₗ[R] M} {E : M →ₗ[R] V} {X : M ≃ₗ[R] M} {q ξ : Rˣ}
  (hw : ∀ x, F (X x) = (q : R) • X (F x))
  (he : ∀ x, E (X x) = (ξ : R) • E x)

include hw he

/-- The eigenvalue at site l is forced by the commutation relation and the
origin eigenvalue. This includes sites reached by negative powers. -/
theorem apply_zpow_X (l : ℤ) (x : M) :
    E ((F ^ l) (X x)) = (↑(q ^ l * ξ) : R) • E ((F ^ l) x) := by
  induction l using Int.inductionOn' (b := 0) generalizing x with
  | zero => simpa using he x
  | succ k _ ih =>
    rw [zpow_add_one, mul_apply_eq_comp, hw, map_smul, map_smul, ih, mul_apply_eq_comp,
      add_comm k, zpow_one_add, mul_assoc, Units.val_mul q _, mul_smul]
  | pred k _ ih =>
    have hb (y : M) : F.symm (X y) = (↑q⁻¹ : R) • X (F.symm y) := by
      apply F.injective
      rw [F.apply_symm_apply, map_smul, hw, F.apply_symm_apply, smul_smul,
        Units.inv_mul, one_smul]
    rw [zpow_sub, zpow_one, mul_apply_eq_comp, show F⁻¹ = F.symm from rfl, hb,
      map_smul, map_smul, ih, mul_apply_eq_comp, show k - 1 = -1 + k by omega,
      zpow_add, zpow_neg_one,
      mul_assoc, Units.val_mul q⁻¹ _, mul_smul]

/-- In degree n the X-eigenvalue has the signed orbit exponent. -/
theorem coefficient_apply_X (n : ℤ) (x : M) :
    coefficient ha F E n (X x) =
      (↑(q ^ ((1 - a) / 2 - a * n) * ξ) : R) • coefficient ha F E n x :=
  apply_zpow_X hw he ((degreeEquiv a ha).symm n) x

/-- X preserves every step since the orbit values are units. -/
theorem map_X_step (s : ℤ) :
    (vanishingStep (coefficient ha F E) s).map X.toLinearMap =
      vanishingStep (coefficient ha F E) s := by
  ext y
  obtain ⟨x, rfl⟩ := X.surjective y
  rw [Submodule.mem_map_equiv, X.symm_apply_apply, mem_vanishingStep, mem_vanishingStep]
  refine forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  rw [coefficient_apply_X ha hw he]
  exact ((q ^ ((1 - a) / 2 - a * n) * ξ).isUnit.smul_eq_zero).symm

/-- The signed center operator is X⁻¹ for a positive label and q⁻¹ X
for a negative one. Its degree-n eigenvalue is qⁿ t when ξ = t^(-a). -/
theorem coefficient_apply_center {t : Rˣ} (ht : ξ = t ^ (-a)) (n : ℤ) (x : M) :
    coefficient ha F E n (if a = 1 then X.symm x else (↑q⁻¹ : R) • X x) =
      (↑(q ^ n * t) : R) • coefficient ha F E n x := by
  rcases ha with rfl | rfl
  · have h := coefficient_apply_X (a := 1) (.inl rfl) hw he n (X.symm x)
    rw [X.apply_symm_apply] at h
    rw [ite_eq_left rfl, h, smul_smul, ← Units.val_mul, ht]
    simp [zpow_neg, mul_comm, mul_assoc]
  · rw [ite_eq_right (by decide), map_smul, coefficient_apply_X (a := -1) (.inr rfl) hw he,
      smul_smul,
      ← Units.val_mul, ht]
    simp [zpow_add, mul_assoc]

omit hw he in
/-- For the origin quotient of the sum lattice by the intersection lattice,
the degree condition selects the large lattice at and above the cutoff,
and the small lattice strictly below it. -/
theorem mem_step_quotient_iff (L₀ L₁ : Submodule R V) (g : M →ₗ[R] ↥(L₀ ⊔ L₁))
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

omit hw he in
/-- At the origin, scalar action on the quotient is equivalent to the local
equation killing the image modulo the intersection. -/
theorem quotient_apply_X_iff (L₀ L₁ : Submodule R V) (g : M →ₗ[R] ↥(L₀ ⊔ L₁))
    (X : M ≃ₗ[R] M) (ξ : Rˣ) :
    (∀ x, (((L₀ ⊓ L₁).comap (L₀ ⊔ L₁).subtype).mkQ ∘ₗ g) (X x) =
      (ξ : R) • (((L₀ ⊓ L₁).comap (L₀ ⊔ L₁).subtype).mkQ ∘ₗ g) x) ↔
    ∀ x, (g (X x) : V) - (ξ : R) • (g x : V) ∈ L₀ ⊓ L₁ := by
  refine forall_congr' fun x ↦ ?_
  rw [comp_apply, comp_apply, ← map_smul, ← sub_eq_zero, ← map_sub]
  exact Submodule.Subquotient.mk_eq_zero_iff _

/-- If the q-powers are separated, every origin value can be attained at
any specified degree with all earlier coefficients zero. -/
theorem range_coefficient_step (hfin : ∀ x, (Function.support fun l : ℤ ↦ E ((F ^ l) x)).Finite)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (s : ℤ) :
    range ((coefficient ha F E s).domRestrict (vanishingStep (coefficient ha F E) s)) =
      range E := by
  let t := ξ ^ (-a)
  have ht : ξ = t ^ (-a) := by
    rcases ha with rfl | rfl <;> simp [t]
  let Z : Module.End R M :=
    if a = 1 then X.symm.toLinearMap else (↑q⁻¹ : R) • X.toLinearMap
  have hz (n : ℤ) (x : M) : coefficient ha F E n (Z x) =
      (↑(q ^ n * t) : R) • coefficient ha F E n x := by
    simpa [Z, ite_apply, apply_ite] using coefficient_apply_center ha hw he ht n x
  have hu (i : ℤ) (hi : i < s) : IsUnit ((↑(q ^ s * t) : R) - ↑(q ^ i * t)) := by
    rw [Units.val_mul, Units.val_mul, ← sub_mul]
    exact (Units.isUnit_zpow_sub_zpow_of_lt hq s i hi).mul t.isUnit
  rw [range_domRestrict_vanishingStep hz (exhaustive ha F E hfin) s hu]
  rw [coefficient, range_comp_of_range_eq_top _ (range_eq_top.mpr (LinearEquiv.surjective _))]

/-- All vertical grades identify with the image of the one origin coefficient. -/
noncomputable def gradeEquivRange (hfin : ∀ x, (Function.support fun l : ℤ ↦ E ((F ^ l) x)).Finite)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (s : ℤ) :
    (vanishingStep (coefficient ha F E) s).Subquotient
      (vanishingStep (coefficient ha F E) (s + 1)) ≃ₗ[R] range E :=
  (vanishingGradeEquiv _ _).trans
    (LinearEquiv.ofEq _ _ (range_coefficient_step ha hw he hfin hq s))

@[simp] theorem gradeEquivRange_mk
    (hfin : ∀ x, (Function.support fun l : ℤ ↦ E ((F ^ l) x)).Finite)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (s : ℤ)
    (x : vanishingStep (coefficient ha F E) s) :
    (gradeEquivRange ha hw he hfin hq s (Submodule.Quotient.mk x)).val =
      coefficient ha F E s x := by
  exact vanishingGradeEquiv_mk _ _ _

end QPainleve.FiniteOrbit
