/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# Power series in a ramified parameter

Over any commutative coefficient ring the formal disc with coordinate `u` is the
finite free chart `u^m = c z` over the formal disc with coordinate `z`, for any
positive `m` and unit `c`. Cartier operators recover the coefficients of the
power basis even if the ramification index vanishes in the coefficient ring.

For a toric endpoint the unit is `c = τ^n`. The construction commutes with changing
coefficients and requires no choice of a root of the coefficient unit.
-/

public noncomputable section

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] (m : ℕ) [NeZero m] (c : Rˣ)

/-- The base parameter maps to `c⁻¹ u^m` in the formal coordinate `u`. -/
def ramifiedExpansion : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  (expand m (NeZero.ne m)).comp (rescaleAlgHom (↑c⁻¹ : R))

theorem ramifiedExpansion_apply (f : R⟦X⟧) :
    ramifiedExpansion m c f = expand m (NeZero.ne m) (rescale (↑c⁻¹ : R) f) := by
  rw [ramifiedExpansion, AlgHom.comp_apply]
  exact congrArg _ (RingHom.congr_fun (coe_rescaleAlgHom _) _)

@[simp]
theorem ramifiedExpansion_X : ramifiedExpansion m c X = C (↑c⁻¹ : R) * X ^ m := by
  simp [ramifiedExpansion_apply, expand_C]

@[simp]
theorem ramifiedExpansion_C (r : R) : ramifiedExpansion m c (C r) = C r := by
  exact (ramifiedExpansion m c).commutes r

/-- Formation of the power-series extension is natural in the coefficient ring. -/
@[simp]
theorem map_ramifiedExpansion (f : R →+* S) (u : R⟦X⟧) :
    map f (ramifiedExpansion m c u) =
      ramifiedExpansion m (Units.map (f : R →* S) c) (map f u) := by
  simp [ramifiedExpansion_apply, map_expand, rescale_map]

/-- Changing the parameter by a unit rescales the relation by the inverse of its
`m`-th power. In particular two twists in the same power class give isomorphic charts. -/
theorem rescale_ramifiedExpansion (b : Rˣ) (f : R⟦X⟧) :
    rescale (b : R) (ramifiedExpansion m c f) =
      ramifiedExpansion m (c * (b ^ m)⁻¹) f := by
  rw [ramifiedExpansion_apply, ramifiedExpansion_apply, rescale_expand, rescale_rescale]
  simp [mul_comm]

/-- Shifting a Bézout coefficient `n` by `m k` rescales the ramified parameter by
`t^k` over the same base. -/
theorem rescale_ramifiedExpansion_zpow (k n : ℤ) (f : R⟦X⟧) :
    rescale (↑(c ^ k) : R) (ramifiedExpansion m (c ^ (n + m * k)) f) =
      ramifiedExpansion m (c ^ n) f := by
  rw [rescale_ramifiedExpansion, zpow_add, mul_comm (m : ℤ), zpow_mul, zpow_natCast,
    mul_inv_cancel_right]

/-- The degree-`i` coefficient of the ramified power basis is the `i`-th Cartier
component with the unit rescaling undone. -/
theorem rescale_cartier_sum_ramifiedExpansion (p : Fin m → R⟦X⟧) (i : Fin m) :
    rescale (c : R) (cartier R m i
      (∑ j : Fin m, ramifiedExpansion m c (p j) * X ^ (j : ℕ))) = p i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [mul_comm, ramifiedExpansion_apply,
      cartier_X_pow_mul_expand (NeZero.ne m) i.isLt i.isLt, ite_eq_left rfl]
    simp [rescale_rescale]
  · intro j _ hji
    rw [mul_comm, ramifiedExpansion_apply,
      cartier_X_pow_mul_expand (NeZero.ne m) i.isLt j.isLt, ite_eq_right (Fin.val_ne_of_ne hji)]
  · simp

/-- The basis map for a unit twist of the ramified power-series extension is bijective. -/
theorem bijective_sum_ramifiedExpansion_mul_X_pow :
    Function.Bijective (fun p : Fin m → R⟦X⟧ ↦
      ∑ j : Fin m, ramifiedExpansion m c (p j) * X ^ (j : ℕ)) := by
  have hb := (TauCeti.FormalCoordinate.homothety c⁻¹).substAlgEquiv.bijective
  rw [funext (TauCeti.FormalCoordinate.substAlgEquiv_homothety_apply c⁻¹)] at hb
  simpa only [Function.comp_def, Pi.map_apply, ramifiedExpansion_apply, mul_comm] using
    (bijective_sum_X_pow_mul_expand (R := R) m (NeZero.ne m)).comp
      (Function.Bijective.piMap fun _ : Fin m ↦ hb)

/-- The power basis reconstructs every series from the explicitly rescaled Cartier sections. -/
theorem sum_ramifiedExpansion_cartier_mul_X_pow (f : R⟦X⟧) :
    (∑ i : Fin m, ramifiedExpansion m c (rescale (c : R) (cartier R m i f)) * X ^ (i : ℕ)) = f := by
  obtain ⟨p, rfl⟩ := (bijective_sum_ramifiedExpansion_mul_X_pow m c).surjective f
  simp only [rescale_cartier_sum_ramifiedExpansion]

/-- The formal base embeds in the ramified disc, over arbitrary coefficient rings. -/
theorem ramifiedExpansion_injective : Function.Injective (ramifiedExpansion m c) :=
  by
    intro f g he
    rw [ramifiedExpansion_apply, ramifiedExpansion_apply] at he
    have hi := (TauCeti.FormalCoordinate.homothety c⁻¹).substAlgEquiv.injective
    rw [funext (TauCeti.FormalCoordinate.substAlgEquiv_homothety_apply c⁻¹)] at hi
    exact hi (expand_injective _ _ he)

/-- Linear combinations of powers of the ramified variable over the image of the
base give every power series uniquely. -/
theorem bijective_linearCombination_ramifiedExpansion :
    Function.Bijective (Fintype.linearCombination (ramifiedExpansion m c).range
      (fun i : Fin m ↦ (X : R⟦X⟧) ^ (i : ℕ))) := by
  let e := AlgEquiv.ofInjective (ramifiedExpansion m c) (ramifiedExpansion_injective m c)
  apply (Function.Bijective.of_comp_iff _ (Function.Bijective.piMap
    (fun _ : Fin m ↦ e.bijective))).mp
  simpa only [Function.comp_def, Fintype.linearCombination_apply, Pi.map_apply, Subalgebra.smul_def,
    smul_eq_mul, e, AlgEquiv.ofInjective_apply] using bijective_sum_ramifiedExpansion_mul_X_pow m c

/-- The free basis of the ramified extension, descending the scalar ring to the image
of the base parameter map. -/
def ramifiedBasis :
    Module.Basis (Fin m) (ramifiedExpansion m c).range R⟦X⟧ :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _
    (bijective_linearCombination_ramifiedExpansion m c)).symm

@[simp]
theorem ramifiedBasis_apply (i : Fin m) : ramifiedBasis m c i = X ^ (i : ℕ) := by
  simp [ramifiedBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.ofBijective_apply,
    Fintype.linearCombination_apply, Pi.single_apply]

/-- The power basis has an explicit inverse: its coordinates are computed by the
Cartier sections, transported through the base parameter map. -/
theorem ramifiedBasis_repr (f : R⟦X⟧) (i : Fin m) :
    ↑((ramifiedBasis m c).repr f i) =
      ramifiedExpansion m c (rescale (c : R) (cartier R m i f)) := by
  obtain ⟨p, rfl⟩ := (bijective_sum_ramifiedExpansion_mul_X_pow m c).surjective f
  rw [rescale_cartier_sum_ramifiedExpansion]
  let e := AlgEquiv.ofInjective (ramifiedExpansion m c) (ramifiedExpansion_injective m c)
  have he : (∑ j : Fin m, ramifiedExpansion m c (p j) * X ^ (j : ℕ)) =
      (ramifiedBasis m c).equivFun.symm (fun j ↦ e (p j)) := by
    simp [Module.Basis.equivFun_symm_apply, Subalgebra.smul_def, e]
  dsimp only
  rw [he, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact AlgEquiv.ofInjective_apply _ _ _

/-- The equation of the finite chart for the parameter `X` on the base. -/
abbrev ramifiedEquation (m : ℕ) (c : Rˣ) : Polynomial (PowerSeries R) :=
  Polynomial.X ^ m - Polynomial.C (C (c : R) * X)

private theorem eval₂_ramifiedEquation :
    (ramifiedEquation m c).eval₂ (ramifiedExpansion m c : R⟦X⟧ →+* R⟦X⟧) X = 0 := by
  simp only [ramifiedEquation, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, map_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.coe_coe, ramifiedExpansion_C,
    ramifiedExpansion_X]
  rw [← mul_assoc, ← map_mul]
  simp

/-- Send the formal root of `U^m - c z` to the variable in the ramified chart. -/
private def ramifiedLift : AdjoinRoot (ramifiedEquation m c) →ₐ[R] R⟦X⟧ :=
  AdjoinRoot.liftAlgHom _ (ramifiedExpansion m c) X (eval₂_ramifiedEquation m c)

@[simp]
private theorem ramifiedLift_root :
    ramifiedLift m c (AdjoinRoot.root (ramifiedEquation m c)) = X :=
  by rw [ramifiedLift, AdjoinRoot.liftAlgHom_root]

@[simp]
private theorem ramifiedLift_of (f : R⟦X⟧) :
    ramifiedLift m c (AdjoinRoot.of (ramifiedEquation m c) f) = ramifiedExpansion m c f :=
  by rw [ramifiedLift, AdjoinRoot.liftAlgHom_of]

/-- The truncated powers give the same coefficient coordinates in the quotient and in
the power-series ring. This proves bijectivity without division by the degree. -/
private theorem ramifiedLift_bijective : Function.Bijective (ramifiedLift m c) := by
  cases subsingleton_or_nontrivial R with
  | inl hs =>
    have := Module.subsingleton R (AdjoinRoot (ramifiedEquation m c))
    have := Module.subsingleton R (PowerSeries R)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr ht =>
    let b := AdjoinRoot.basisXPowSubC m (C (c : R) * X)
    exact (Function.Bijective.of_comp_iff (ramifiedLift m c) b.equivFun.symm.bijective).mp (by
      convert bijective_sum_ramifiedExpansion_mul_X_pow m c using 1
      funext p
      rw [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, ramifiedLift_of]
      rw [show b i = AdjoinRoot.root (ramifiedEquation m c) ^ (i : ℕ) from
        AdjoinRoot.basisXPowSubC_apply _ _ _, map_pow, ramifiedLift_root])

/-- The finite root chart on a power-series disc is itself a power-series disc. -/
def ramifiedEquiv : AdjoinRoot (ramifiedEquation m c) ≃ₐ[R] R⟦X⟧ :=
  AlgEquiv.ofBijective (ramifiedLift m c) (ramifiedLift_bijective m c)

@[simp]
theorem ramifiedEquiv_root :
    ramifiedEquiv m c (AdjoinRoot.root (ramifiedEquation m c)) = X := by
  exact ramifiedLift_root m c

@[simp]
theorem ramifiedEquiv_of (f : R⟦X⟧) :
    ramifiedEquiv m c (AdjoinRoot.of (ramifiedEquation m c) f) = ramifiedExpansion m c f := by
  exact ramifiedLift_of m c f

@[simp]
theorem ramifiedEquiv_symm_X :
    (ramifiedEquiv m c).symm X = AdjoinRoot.root (ramifiedEquation m c) :=
  (AlgEquiv.symm_apply_eq _).mpr (ramifiedEquiv_root _ _).symm

@[simp]
theorem ramifiedEquiv_symm_ramifiedExpansion (f : R⟦X⟧) :
    (ramifiedEquiv m c).symm (ramifiedExpansion m c f) =
      AdjoinRoot.of (ramifiedEquation m c) f :=
  (AlgEquiv.symm_apply_eq _).mpr (ramifiedEquiv_of _ _ _).symm

omit [NeZero m] in
/-- A change of coefficients sends the finite chart equation to the corresponding equation. -/
theorem map_ramifiedEquation (f : R →+* S) :
    (ramifiedEquation m c).map (map f) = ramifiedEquation m (Units.map (f : R →* S) c) := by
  simp [ramifiedEquation]

/-- The transformation from the quotient presentation to the ramified coordinate
commutes with coefficient maps over arbitrary rings. -/
theorem map_ramifiedEquiv (f : R →+* S) (u : AdjoinRoot (ramifiedEquation m c)) :
    map f (ramifiedEquiv m c u) =
      ramifiedEquiv m (Units.map (f : R →* S) c)
        (AdjoinRoot.map (map f) _ _
          (dvd_of_eq (map_ramifiedEquation m c f).symm) u) := by
  have he : (map f).comp (ramifiedEquiv m c).toRingEquiv.toRingHom =
      (ramifiedEquiv m (Units.map (f : R →* S) c)).toRingEquiv.toRingHom.comp
        (AdjoinRoot.map (map f) _ _ (dvd_of_eq (map_ramifiedEquation m c f).symm)) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · apply RingHom.ext
      intro r
      simp
    · simp
  exact DFunLike.congr_fun he u

/-- Maps on the ramified disc are determined by their restriction to the base
together with the image of the ramified parameter. -/
theorem ramifiedExpansion_ext {T : Type*} [Semiring T] {F G : R⟦X⟧ →+* T}
    (h : ∀ f, F (ramifiedExpansion m c f) = G (ramifiedExpansion m c f))
    (hX : F X = G X) : F = G := by
  apply RingHom.ext
  intro u
  obtain ⟨p, rfl⟩ := (bijective_sum_ramifiedExpansion_mul_X_pow m c).surjective u
  simp only [map_sum, map_mul, map_pow, h, hX]

/-- Points over a fixed base point correspond to roots of the ramified equation.
In particular, this works for maps into arbitrary test rings. -/
def ramifiedFiberEquiv (g : R⟦X⟧ →+* S) :
    {F : R⟦X⟧ →+* S // ∀ f, F (ramifiedExpansion m c f) = g f} ≃
      {u : S // u ^ m = g (C (c : R) * X)} where
  toFun F := ⟨F.val X, by
    rw [← F.property, map_mul (ramifiedExpansion m c), ramifiedExpansion_C, ramifiedExpansion_X,
      ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, map_pow]⟩
  invFun u :=
    let h : (ramifiedEquation m c).eval₂ g u.val = 0 := by
      simp [ramifiedEquation, u.property]
    ⟨(AdjoinRoot.lift g u.val h).comp (ramifiedEquiv m c).symm.toRingEquiv.toRingHom,
      fun f ↦ by
        change AdjoinRoot.lift g u.val h ((ramifiedEquiv m c).symm _) = _
        rw [ramifiedEquiv_symm_ramifiedExpansion, AdjoinRoot.lift_of]⟩
  left_inv F := by
    apply Subtype.ext
    apply ramifiedExpansion_ext m c
    · intro f
      simp [F.property, AdjoinRoot.lift_of]
    · simp [AdjoinRoot.lift_root]
  right_inv u := by
    apply Subtype.ext
    simp [AdjoinRoot.lift_root]

@[simp]
theorem ramifiedFiberEquiv_apply (g : R⟦X⟧ →+* S)
    (F : {F : R⟦X⟧ →+* S // ∀ f, F (ramifiedExpansion m c f) = g f}) :
    (ramifiedFiberEquiv m c g F).val = F.val X := by rfl

@[simp]
theorem ramifiedFiberEquiv_symm_apply_X (g : R⟦X⟧ →+* S)
    (u : {u : S // u ^ m = g (C (c : R) * X)}) :
    ((ramifiedFiberEquiv m c g).symm u).val X = u.val := by
  rw [← ramifiedFiberEquiv_apply m c g, Equiv.apply_symm_apply]

/-- The preimage of the punctured base is the punctured ramified disc. -/
theorem isUnit_ramifiedExpansion_X_iff {T : Type*} [Semiring T] (F : R⟦X⟧ →+* T) :
    IsUnit (F (ramifiedExpansion m c X)) ↔ IsUnit (F X) := by
  rw [ramifiedExpansion_X, map_mul, map_pow,
    ← isUnit_pow_iff (a := F X) (NeZero.ne m)]
  exact Units.isUnit_units_mul (Units.map (F.comp C : R →* T) c⁻¹) _

end PowerSeries
