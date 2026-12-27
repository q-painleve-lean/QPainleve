/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
import Mathlib.LinearAlgebra.Basis.Bilinear
public import TauCeti.Algebra.QuantumTorus.Map
import TauCeti.Algebra.Group.Units.Basic

/-!
# Changes of coordinates for the integral quantum torus

Changing a positive basis permutes the normalized characters, while a translation
rescales them by a character of the lattice. These operations commute with extension
of scalars, including along non-flat maps.
-/

public noncomputable section

open TauCeti Multiplicative TensorProduct

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommSemiring R] (q : Rˣ)

/-- The positive changes of basis are exactly those with determinant one. -/
theorem skew_map_iff_det_eq_one (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) :
    (∀ m n, skew (e m) (e n) = skew m n) ↔
      LinearMap.det e.toIntLinearEquiv.toLinearMap = 1 := by
  let b := Module.Basis.finTwoProd ℤ
  let f := e.toIntLinearEquiv.toLinearMap
  have ha : LinearMap.IsAlt skew := skew_isAlt
  constructor
  · intro h
    have hn : skew ≠ 0 := by
      intro hz
      have hh := skew_apply (1, 0) (0, 1)
      simp [hz] at hh
    apply LinearMap.det_eq_of_compl₁₂_self_eq_smul b ha hn
    rw [one_smul]
    exact LinearMap.ext fun m ↦ LinearMap.ext fun n ↦ h m n
  · intro h m n
    have he := ha.compl₁₂_self_eq_det_smul b f
    rw [show LinearMap.det f = 1 from h, one_smul] at he
    exact DFunLike.congr_fun (DFunLike.congr_fun he m) n

theorem twist_map (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (he : ∀ m n, skew (e m) (e n) = skew m n)
    (m n : ℤ × ℤ) : twist (e m) (e n) = twist m n := by
  rw [twist_eq, he, ← map_add, ε_map, ε_map, ε_map, twist_eq]

variable (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (he : ∀ m n, skew (e m) (e n) = skew m n)
  (γ : Multiplicative (ℤ × ℤ) →* Rˣ)

/-- Pullback under a change of positive coordinates and origin. -/
def change (he : ∀ m n, skew (e m) (e n) = skew m n) : Torus q ≃ₐ[R] Torus q :=
  (TwistedMonoidAlgebra.equivOfCoboundary (factor q) (factor q) γ
    (fun a b ↦ by rw [map_mul γ])).trans
    (TwistedMonoidAlgebra.domCongr (AddEquiv.toMultiplicative e) fun a b ↦ by
      rw [factor_apply, factor_apply]
      exact congrArg (fun i : ℤ ↦ q ^ i) (twist_map e he a.toAdd b.toAdd).symm)

@[simp] theorem change_Z (m : ℤ × ℤ) :
    change q e γ he (Z q m) = (γ (ofAdd m) : R) • Z q (e m) := by
  rw [change, Z_def, AlgEquiv.trans_apply, TwistedMonoidAlgebra.equivOfCoboundary_of,
    map_smul, TwistedMonoidAlgebra.domCongr_of, Z_def]
  rfl

@[simp] theorem change_symm_Z (m : ℤ × ℤ) :
    (change q e γ he).symm (Z q m) =
      (↑(γ (ofAdd (e.symm m)))⁻¹ : R) • Z q (e.symm m) := by
  apply (change q e γ he).injective
  simp [smul_smul]

/-- The inverse translation is pulled back along the inverse lattice map. -/
theorem change_symm :
    (change q e γ he).symm =
      change q e.symm (γ.comp (AddEquiv.toMultiplicative e.symm).toMonoidHom)⁻¹
        (fun m n ↦ by simpa using (he (e.symm m) (e.symm n)).symm) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply TwistedMonoidAlgebra.algHom_ext
  intro i
  rw [← ofAdd_toAdd i, ← Z_def]
  simp

@[simp] theorem change_refl :
    change q (AddEquiv.refl _) 1 (fun _ _ ↦ rfl) = AlgEquiv.refl := by
  suffices h : ∀ m, change q (AddEquiv.refl _) 1 (fun _ _ ↦ rfl) (Z q m) = Z q m from
    AlgEquiv.coe_toAlgHom_injective <| TwistedMonoidAlgebra.algHom_ext fun a ↦ by
      simpa [Z_def] using h a.toAdd
  intro m
  erw [change_Z]
  simp

/-- The second translation is evaluated on characters in the intermediate coordinates. -/
theorem change_trans (d : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (hd : ∀ m n, skew (d m) (d n) = skew m n)
    (δ : Multiplicative (ℤ × ℤ) →* Rˣ) :
    (change q e γ he).trans (change q d δ hd) =
      change q (e.trans d) (γ * δ.comp (AddEquiv.toMultiplicative e).toMonoidHom)
        (fun m n ↦ (hd _ _).trans (he m n)) := by
  suffices h : ∀ m, ((change q e γ he).trans (change q d δ hd)) (Z q m) =
      change q (e.trans d) (γ * δ.comp (AddEquiv.toMultiplicative e).toMonoidHom)
        (fun m n ↦ (hd _ _).trans (he m n)) (Z q m) from
    AlgEquiv.coe_toAlgHom_injective <| TwistedMonoidAlgebra.algHom_ext fun a ↦ by
      simpa [Z_def] using h a.toAdd
  intro m
  refine Eq.trans ?_ (change_Z q (e.trans d) (fun m n ↦ (hd _ _).trans (he m n))
    (γ * δ.comp (AddEquiv.toMultiplicative e).toMonoidHom) m).symm
  rw [AlgEquiv.trans_apply, change_Z, map_smul, change_Z, mul_apply,
    Units.val_mul, mul_smul]
  rfl

section Scalars

variable {S : Type*} [CommSemiring S] [Algebra R S] (r : Sˣ)
  (hr : algebraMap R S (q : R) = (r : S))

private def extendLinear : S ⊗[R] Torus q ≃ₗ[S] Torus r :=
  ((basis q).baseChange S).equiv (basis r) (Equiv.refl _)

private theorem extendLinear_Z (m : ℤ × ℤ) :
    extendLinear q r (1 ⊗ₜ[R] Z q m) = Z r m := by
  rw [← basis_apply, ← Module.Basis.baseChange_apply, extendLinear, Module.Basis.equiv_apply]
  exact basis_apply r m

/-- Extension of scalars for the integral quantum torus, with no flatness hypothesis. -/
def baseChange (hr : algebraMap R S (q : R) = (r : S)) :
    S ⊗[R] Torus q ≃ₐ[S] Torus r :=
  AlgEquiv.ofLinearEquiv (extendLinear q r) <|
    (LinearMap.map_mul_iff (extendLinear q r).toLinearMap).mpr <|
    LinearMap.ext_basis ((basis q).baseChange S) ((basis q).baseChange S) fun m n ↦ by
      change extendLinear q r (_ * _) = extendLinear q r _ * extendLinear q r _
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, basis_apply,
        basis_apply, extendLinear_Z, extendLinear_Z, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, Z_mul, Z_mul, TensorProduct.tmul_smul, algebra_compatible_smul S,
        map_smul, Units.map_val_zpow hr, extendLinear_Z]

@[simp] theorem baseChange_tmul_Z (s : S) (m : ℤ × ℤ) :
    baseChange q r hr (s ⊗ₜ[R] Z q m) = s • Z r m := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  exact congrArg (s • ·) (extendLinear_Z q r m)

@[simp] theorem baseChange_symm_Z (m : ℤ × ℤ) :
    (baseChange q r hr).symm (Z r m) = 1 ⊗ₜ[R] Z q m := by
  simp [AlgEquiv.symm_apply_eq]

/-- Extension along the identity agrees with the left unit constraint. -/
@[simp] theorem baseChange_self : baseChange q q rfl = Algebra.TensorProduct.lid R _ := by
  apply AlgEquiv.toLinearEquiv_injective
  apply ((basis q).baseChange R).ext'
  intro m
  rw [Module.Basis.baseChange_apply, basis_apply]
  simp

/-- Extending twice agrees with direct extension along the scalar tower. -/
theorem baseChange_tower {T : Type*} [CommSemiring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (t : Tˣ) (ht : algebraMap S T (r : S) = (t : T)) :
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := T) (A₁ := T))
      (baseChange q r hr)).trans (baseChange r t ht) =
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S (Torus q) T).trans
        (baseChange q t (by rw [IsScalarTower.algebraMap_apply R S T, hr, ht])) := by
  apply AlgEquiv.toLinearEquiv_injective
  apply (((basis q).baseChange S).baseChange T).ext'
  intro m
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, basis_apply]
  simp

theorem baseChange_change :
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S))
      (change q e γ he)).trans (baseChange q r hr) =
      (baseChange q r hr).trans
        (change r e ((Units.map (algebraMap R S).toMonoidHom).comp γ) he) := by
  suffices h : ∀ m, baseChange q r hr (1 ⊗ₜ[R] change q e γ he (Z q m)) =
      change r e ((Units.map (algebraMap R S).toMonoidHom).comp γ) he
        (baseChange q r hr (1 ⊗ₜ[R] Z q m)) by
    apply AlgEquiv.toLinearEquiv_injective
    apply ((basis q).baseChange S).ext'
    intro m
    rw [Module.Basis.baseChange_apply, basis_apply]
    exact h m
  intro m
  rw [change_Z, TensorProduct.tmul_smul, algebra_compatible_smul S, map_smul,
    baseChange_tmul_Z, baseChange_tmul_Z, one_smul, one_smul, change_Z]
  rfl

end Scalars

variable {S T : Type*} [CommSemiring S] [CommSemiring T] (r : Sˣ) (t : Tˣ)
  (φ : R →+* S) (hφ : φ (q : R) = (r : S))

/-- The map of integral tori induced by a coefficient homomorphism. -/
def mapCoeffs : Torus q →+* Torus r :=
  letI := φ.toAlgebra
  (baseChange q r hφ).toRingEquiv.toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

@[simp] theorem mapCoeffs_Z (m : ℤ × ℤ) :
    mapCoeffs q r φ hφ (Z q m) = Z r m := by
  let _ := φ.toAlgebra
  exact extendLinear_Z q r m

@[simp] theorem mapCoeffs_smul (a : R) (x : Torus q) :
    mapCoeffs q r φ hφ (a • x) = φ a • mapCoeffs q r φ hφ x := by
  let _ := φ.toAlgebra
  change baseChange q r hφ (1 ⊗ₜ[R] (a • x)) =
    φ a • baseChange q r hφ (1 ⊗ₜ[R] x)
  rw [TensorProduct.tmul_smul, algebra_compatible_smul S, map_smul]
  rfl

@[simp] theorem mapCoeffs_algebraMap (a : R) :
    mapCoeffs q r φ hφ (algebraMap R (Torus q) a) = algebraMap S (Torus r) (φ a) := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Every coefficient of a finite expansion is transported by the coefficient map. -/
@[simp] theorem basis_repr_mapCoeffs (x : Torus q) (m : ℤ × ℤ) :
    (basis r).repr (mapCoeffs q r φ hφ x) m = φ ((basis q).repr x m) := by
  let _ := φ.toAlgebra
  change (basis r).repr (extendLinear q r (1 ⊗ₜ[R] x)) m = _
  simp [extendLinear, Module.Basis.equiv, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
  rfl

/-- Comparison with the ordered model commutes with every coefficient map. -/
theorem mapCoeffs_ordered (x : Torus q) :
    orderedEquiv r (mapCoeffs q r φ hφ x) =
      QuantumTorus.mapRingHom ordered φ hφ (orderedEquiv q x) := by
  have he : (orderedEquiv r).toRingEquiv.toRingHom.comp
      ((mapCoeffs q r φ hφ).comp (orderedEquiv q).symm.toRingEquiv.toRingHom) =
      QuantumTorus.mapRingHom ordered φ hφ := by
    apply QuantumTorus.ringHom_ext
    · intro a
      simp
    · intro m
      change orderedEquiv r (mapCoeffs q r φ hφ ((orderedEquiv q).symm _)) = _
      rw [orderedEquiv_symm_monomial, mapCoeffs_smul, mapCoeffs_Z, map_smul,
        orderedEquiv_Z, QuantumTorus.mapRingHom_monomial]
      rw [Units.map_val_zpow hφ]
      simp [smul_smul]
  simpa using DFunLike.congr_fun he (orderedEquiv q x)

/-- Transport through the square-root comparison on the chosen root and its image. -/
theorem mapCoeffs_square (u : Rˣ) (hu : q = u ^ 2)
    (v : Sˣ) (hv : r = v ^ 2) (hφu : φ (u : R) = (v : S)) (x : Torus q) :
    squareEquiv r v hv (mapCoeffs q r φ hφ x) =
      QuantumTorus.mapRingHom skew φ hφu (squareEquiv q u hu x) := by
  have he : (squareEquiv r v hv).toRingEquiv.toRingHom.comp
      ((mapCoeffs q r φ hφ).comp (squareEquiv q u hu).symm.toRingEquiv.toRingHom) =
      QuantumTorus.mapRingHom skew φ hφu := by
    apply QuantumTorus.ringHom_ext
    · intro a
      simp
    · intro m
      simp [Units.map_val_zpow hφu, smul_smul]
  simpa using DFunLike.congr_fun he (squareEquiv q u hu x)

/-- A pure tensor is evaluated by mapping coefficients, then scaling. -/
theorem baseChange_tmul {S : Type*} [CommSemiring S] [Algebra R S] (r : Sˣ)
    (hr : algebraMap R S (q : R) = (r : S)) (s : S) (x : Torus q) :
    baseChange q r hr (s ⊗ₜ[R] x) = s • mapCoeffs q r (algebraMap R S) hr x := by
  apply (basis r).repr.injective
  ext m
  rw [map_smul, smul_apply, basis_repr_mapCoeffs]
  change (basis r).repr (extendLinear q r (s ⊗ₜ[R] x)) m = _
  simp [extendLinear, Module.Basis.equiv, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_comm]

@[simp] theorem mapCoeffs_id : mapCoeffs q q (RingHom.id R) rfl = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply (orderedEquiv q).injective
  simp [mapCoeffs_ordered]

theorem mapCoeffs_comp (ψ : S →+* T) (hψ : ψ (r : S) = (t : T)) :
    (mapCoeffs r t ψ hψ).comp (mapCoeffs q r φ hφ) =
      mapCoeffs q t (ψ.comp φ) ((congrArg ψ hφ).trans hψ) := by
  apply RingHom.ext
  intro x
  have h := DFunLike.congr_fun (QuantumTorus.mapRingHom_comp ordered ψ hψ φ hφ)
    (orderedEquiv q x)
  simp only [RingHom.comp_apply] at h
  apply (orderedEquiv t).injective
  simp [mapCoeffs_ordered, h]

theorem mapCoeffs_change (x : Torus q) :
    mapCoeffs q r φ hφ (change q e γ he x) =
      change r e ((Units.map φ.toMonoidHom).comp γ) he (mapCoeffs q r φ hφ x) := by
  let _ := φ.toAlgebra
  exact DFunLike.congr_fun (baseChange_change q e he γ r hφ) (1 ⊗ₜ[R] x)

end QPainleve.IntegralTorus
