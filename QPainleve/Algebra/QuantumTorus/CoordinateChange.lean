/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import Mathlib.LinearAlgebra.Basis.Bilinear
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

theorem ε_map (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (m : ℤ × ℤ) : ε (e m) = ε m := by
  have h : ε (e m) = 0 ↔ ε m = 0 := by
    rw [ε_eq_zero_iff, ε_eq_zero_iff]
    exact ⟨fun hm ↦ by simpa using hm.map e.symm, fun hm ↦ hm.map e⟩
  rw [ε_def, ε_def] at h ⊢
  split_ifs at * <;> omega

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

theorem equiv_ext {f g : Torus q ≃ₐ[R] Torus q} (h : ∀ m, f (Z q m) = g (Z q m)) :
    f = g :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext h

@[simp] theorem change_refl :
    change q (AddEquiv.refl _) 1 (fun _ _ ↦ rfl) = AlgEquiv.refl := by
  apply equiv_ext
  intro m
  erw [change_Z]
  simp

/-- The second translation is evaluated on characters in the intermediate coordinates. -/
theorem change_trans (d : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (hd : ∀ m n, skew (d m) (d n) = skew m n)
    (δ : Multiplicative (ℤ × ℤ) →* Rˣ) :
    (change q e γ he).trans (change q d δ hd) =
      change q (e.trans d) (γ * δ.comp (AddEquiv.toMultiplicative e).toMonoidHom)
        (fun m n ↦ (hd _ _).trans (he m n)) := by
  apply equiv_ext
  intro m
  refine Eq.trans ?_ (change_Z q (e.trans d) (fun m n ↦ (hd _ _).trans (he m n))
    (γ * δ.comp (AddEquiv.toMultiplicative e).toMonoidHom) m).symm
  rw [AlgEquiv.trans_apply, change_Z, map_smul, change_Z, mul_apply,
    Units.val_mul, mul_smul]
  rfl

/-- Translation with the basis fixed. -/
def translate : Torus q ≃ₐ[R] Torus q := change q (AddEquiv.refl _) γ fun _ _ ↦ rfl

theorem translate_def :
    translate q γ = change q (AddEquiv.refl _) γ (fun _ _ ↦ rfl) := (rfl)

@[simp] theorem translate_one : translate q 1 = AlgEquiv.refl := change_refl q

@[simp] theorem translate_Z (m : ℤ × ℤ) :
    translate q γ (Z q m) = (γ (ofAdd m) : R) • Z q m :=
  change_Z q _ _ _ _

theorem translate_mul (δ : Multiplicative (ℤ × ℤ) →* Rˣ) :
    translate q (γ * δ) = (translate q γ).trans (translate q δ) := by
  exact (change_trans q (AddEquiv.refl _) (fun _ _ ↦ rfl) γ
    (AddEquiv.refl _) (fun _ _ ↦ rfl) δ).symm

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

theorem baseChange_one_tmul_Z (m : ℤ × ℤ) :
    baseChange q r hr (1 ⊗ₜ[R] Z q m) = Z r m := extendLinear_Z q r m

@[simp] theorem baseChange_symm_Z (m : ℤ × ℤ) :
    (baseChange q r hr).symm (Z r m) = 1 ⊗ₜ[R] Z q m :=
  (baseChange q r hr).symm_apply_eq.mpr (baseChange_one_tmul_Z q r hr m).symm

@[simp] theorem baseChange_tmul_Z (s : S) (m : ℤ × ℤ) :
    baseChange q r hr (s ⊗ₜ[R] Z q m) = s • Z r m := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, baseChange_one_tmul_Z]

/-- The transition between two trivializations pulls back to the transition
with the same lattice map and the scalar extension of the translation. -/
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
    baseChange_one_tmul_Z, baseChange_one_tmul_Z, change_Z]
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
  exact baseChange_one_tmul_Z q r hφ m

@[simp] theorem mapCoeffs_smul (a : R) (x : Torus q) :
    mapCoeffs q r φ hφ (a • x) = φ a • mapCoeffs q r φ hφ x := by
  let _ := φ.toAlgebra
  change baseChange q r hφ (1 ⊗ₜ[R] (a • x)) =
    φ a • baseChange q r hφ (1 ⊗ₜ[R] x)
  rw [TensorProduct.tmul_smul, algebra_compatible_smul S, map_smul]
  rfl

/-- The images of all normalized monomials characterize extension of coefficients. -/
theorem eq_mapCoeffs (f : Torus q →+* Torus r)
    (hs : ∀ a x, f (a • x) = φ a • f x) (hz : ∀ m, f (Z q m) = Z r m) :
    f = mapCoeffs q r φ hφ := by
  let F : Torus q →ₛₗ[φ] Torus r := { f.toAddMonoidHom with map_smul' := hs }
  let G : Torus q →ₛₗ[φ] Torus r :=
    { (mapCoeffs q r φ hφ).toAddMonoidHom with map_smul' := mapCoeffs_smul q r φ hφ }
  have h : F = G := (basis q).ext fun m ↦ by
    rw [basis_apply]
    exact (hz m).trans (mapCoeffs_Z q r φ hφ m).symm
  exact RingHom.ext fun x ↦ LinearMap.congr_fun h x

@[simp] theorem mapCoeffs_id : mapCoeffs q q (RingHom.id R) rfl = RingHom.id _ :=
  (eq_mapCoeffs q q _ rfl _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)).symm

theorem mapCoeffs_comp (ψ : S →+* T) (hψ : ψ (r : S) = (t : T)) :
    (mapCoeffs r t ψ hψ).comp (mapCoeffs q r φ hφ) =
      mapCoeffs q t (ψ.comp φ) ((congrArg ψ hφ).trans hψ) := by
  apply eq_mapCoeffs
  · intro a x
    simp only [RingHom.comp_apply, mapCoeffs_smul]
  · intro m
    simp

theorem mapCoeffs_change (x : Torus q) :
    mapCoeffs q r φ hφ (change q e γ he x) =
      change r e ((Units.map φ.toMonoidHom).comp γ) he (mapCoeffs q r φ hφ x) := by
  let _ := φ.toAlgebra
  have h := DFunLike.congr_fun (baseChange_change q e he γ r hφ) (1 ⊗ₜ[R] x)
  exact h

end QPainleve.IntegralTorus
