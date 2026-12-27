/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Changes of coordinates for the integral quantum torus

Changing a positive basis permutes the normalized characters, while a translation
rescales them by a character of the lattice. These operations commute with extension
of scalars, including along non-flat maps.
-/

public noncomputable section

open Multiplicative TensorProduct

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommRing R] (q : Rˣ)

private theorem map_mul_of_basis {A B ι : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (b : Module.Basis ι R A) (f : A ≃ₗ[R] B)
    (h : ∀ i j, f (b i * b j) = f (b i) * f (b j)) (x y : A) :
    f (x * y) = f x * f y := by
  have aux (a : A) (ha : ∀ j, f (a * b j) = f a * f (b j)) :
      f (a * y) = f a * f y := by
    have e : f.toLinearMap.comp (LinearMap.mul R A a) =
        (LinearMap.mul R B (f a)).comp f.toLinearMap := b.ext ha
    exact LinearMap.congr_fun e y
  have e : f.toLinearMap.comp ((LinearMap.mul R A).flip y) =
      ((LinearMap.mul R B).flip (f y)).comp f.toLinearMap :=
    b.ext fun i ↦ aux _ (h i)
  exact LinearMap.congr_fun e x

theorem ε_map (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (m : ℤ × ℤ) : ε (e m) = ε m := by
  have he (n : ℤ × ℤ) : n.1 % 2 = 0 ∧ n.2 % 2 = 0 ↔ ∃ a, n = a + a := by
    rw [← Int.even_iff, ← Int.even_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), Prod.ext ha hb⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, rfl⟩, ⟨a.2, rfl⟩⟩
  unfold ε
  refine if_congr ?_ rfl rfl
  rw [he, he]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e.symm a, by rw [← map_add, ← ha, e.symm_apply_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e a, map_add e _ _⟩

theorem twist_map (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (he : ∀ m n, skew (e m) (e n) = skew m n)
    (m n : ℤ × ℤ) : twist (e m) (e n) = twist m n := by
  rw [twist_eq, he, ← map_add, ε_map, ε_map, ε_map, twist_eq]

variable (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (he : ∀ m n, skew (e m) (e n) = skew m n)
  (γ : Multiplicative (ℤ × ℤ) →* Rˣ)

private def changeLinear : Torus q ≃ₗ[R] Torus q :=
  (basis q).equiv (((basis q).reindex e.symm.toEquiv).unitsSMul
    (fun m ↦ γ (ofAdd m))) (Equiv.refl _)

private theorem changeLinear_Z (m : ℤ × ℤ) :
    changeLinear q e γ (Z q m) = (γ (ofAdd m) : R) • Z q (e m) := by
  rw [← basis_apply, changeLinear, Module.Basis.equiv_apply]
  simp [Module.Basis.unitsSMul_apply, Units.smul_def]

/-- Pullback under a change of positive coordinates and origin. -/
def change (he : ∀ m n, skew (e m) (e n) = skew m n) : Torus q ≃ₐ[R] Torus q :=
  AlgEquiv.ofLinearEquiv (changeLinear q e γ) <| map_mul_of_basis (basis q) _ fun m n ↦ by
    rw [basis_apply, basis_apply, Z_mul, map_smul, changeLinear_Z, changeLinear_Z, changeLinear_Z,
      smul_mul_assoc, mul_smul_comm, Z_mul, twist_map e he, map_add e, ofAdd_add, map_mul,
      Units.val_mul, mul_smul]
    rw [smul_comm (↑(q ^ twist m n) : R) (γ (ofAdd m) : R),
      smul_comm (↑(q ^ twist m n) : R) (γ (ofAdd n) : R)]

theorem change_Z (m : ℤ × ℤ) :
    change q e γ he (Z q m) = (γ (ofAdd m) : R) • Z q (e m) :=
  changeLinear_Z q e γ m

theorem equiv_ext {f g : Torus q ≃ₐ[R] Torus q} (h : ∀ m, f (Z q m) = g (Z q m)) :
    f = g := by
  have H : f.toLinearEquiv = g.toLinearEquiv :=
    (basis q).ext' fun m ↦ by rw [basis_apply]; exact h m
  exact AlgEquiv.ext fun a ↦ LinearEquiv.congr_fun H a

theorem change_refl :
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

@[simp] theorem translate_Z (m : ℤ × ℤ) :
    translate q γ (Z q m) = (γ (ofAdd m) : R) • Z q m :=
  change_Z q _ _ _ _

theorem translate_mul (δ : Multiplicative (ℤ × ℤ) →* Rˣ) :
    translate q (γ * δ) = (translate q γ).trans (translate q δ) := by
  apply equiv_ext
  intro m
  simp [mul_smul]

section Scalars

variable {S : Type*} [CommRing S] [Algebra R S] (r : Sˣ)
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
    map_mul_of_basis ((basis q).baseChange S) _ fun m n ↦ by
      have h : Units.map (algebraMap R S).toMonoidHom q = r := Units.ext hr
      have hh (i : ℤ) : algebraMap R S (↑(q ^ i) : R) = ↑(r ^ i) :=
        congrArg Units.val
          ((map_zpow (Units.map (algebraMap R S).toMonoidHom) q i).trans (by rw [h]))
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, basis_apply,
        basis_apply, extendLinear_Z, extendLinear_Z, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, Z_mul, Z_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, hh,
        ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, extendLinear_Z]

@[simp] theorem baseChange_one_tmul_Z (m : ℤ × ℤ) :
    baseChange q r hr (1 ⊗ₜ[R] Z q m) = Z r m := extendLinear_Z q r m

theorem baseChange_tmul_Z (s : S) (m : ℤ × ℤ) :
    baseChange q r hr (s ⊗ₜ[R] Z q m) = s • Z r m := by
  rw [← baseChange_one_tmul_Z q r hr m, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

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
  rw [change_Z, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, baseChange_tmul_Z,
    baseChange_one_tmul_Z, change_Z]
  rfl

end Scalars

variable {S T : Type*} [CommRing S] [CommRing T] (r : Sˣ) (t : Tˣ)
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

theorem mapCoeffs_smul (a : R) (x : Torus q) :
    mapCoeffs q r φ hφ (a • x) = φ a • mapCoeffs q r φ hφ x := by
  let _ := φ.toAlgebra
  change baseChange q r hφ (1 ⊗ₜ[R] (a • x)) =
    φ a • baseChange q r hφ (1 ⊗ₜ[R] x)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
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

theorem mapCoeffs_id : mapCoeffs q q (RingHom.id R) rfl = RingHom.id _ :=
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
