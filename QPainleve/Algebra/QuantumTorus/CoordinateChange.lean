/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.Character.Basic
public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import TauCeti.LinearAlgebra.Determinant.Basic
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
  (TwistedMonoidAlgebra.characterAction (factor q) γ).trans
    (TwistedMonoidAlgebra.domCongr (AddEquiv.toMultiplicative e) fun a b ↦ by
      rw [factor_apply, factor_apply]
      exact congrArg (fun i : ℤ ↦ q ^ i) (twist_map e he a.toAdd b.toAdd).symm)

@[simp] theorem change_Z (m : ℤ × ℤ) :
    change q e γ he (Z q m) = (γ (ofAdd m) : R) • Z q (e m) := by
  rw [change, Z_def, AlgEquiv.trans_apply, TwistedMonoidAlgebra.characterAction_of,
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
  apply algHom_ext_of_generators <;> simp

@[simp] theorem change_refl :
    change q (AddEquiv.refl _) 1 (fun _ _ ↦ rfl) = AlgEquiv.refl := by
  suffices h : ∀ m, change q (AddEquiv.refl _) 1 (fun _ _ ↦ rfl) (Z q m) = Z q m from
    AlgEquiv.coe_toAlgHom_injective (algHom_ext_of_generators (h _) (h _))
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
    AlgEquiv.coe_toAlgHom_injective (algHom_ext_of_generators (h _) (h _))
  intro m
  refine Eq.trans ?_ (change_Z q (e.trans d) (fun m n ↦ (hd _ _).trans (he m n))
    (γ * δ.comp (AddEquiv.toMultiplicative e).toMonoidHom) m).symm
  rw [AlgEquiv.trans_apply, change_Z, map_smul, change_Z, mul_apply,
    Units.val_mul, mul_smul]
  rfl

/-- A coefficient homomorphism carrying the parameter transports the integral factor set. -/
theorem map_factor {S : Type*} [CommSemiring S] {r : Sˣ} {φ : R →+* S}
    (hφ : φ (q : R) = (r : S)) (a b : Multiplicative (ℤ × ℤ)) :
    φ (factor q a b : R) = (factor r a b : S) := by
  rw [factor_apply, factor_apply, Units.map_val_zpow hφ]

section Scalars

variable {S : Type*} [CommSemiring S] [Algebra R S] (r : Sˣ)
  (hr : algebraMap R S (q : R) = (r : S))

/-- Extension of scalars for the integral quantum torus, with no flatness hypothesis. -/
def baseChange (hr : algebraMap R S (q : R) = (r : S)) :
    S ⊗[R] Torus q ≃ₐ[S] Torus r :=
  TwistedMonoidAlgebra.baseChange (factor q) (factor r) (map_factor q hr)

@[simp] theorem baseChange_tmul_Z (s : S) (m : ℤ × ℤ) :
    baseChange q r hr (s ⊗ₜ[R] Z q m) = s • Z r m := by
  rw [Z_def, Z_def]
  exact TwistedMonoidAlgebra.baseChange_tmul_of (factor q) (factor r)
    (map_factor q hr) s (ofAdd m)

@[simp] theorem baseChange_symm_Z (m : ℤ × ℤ) :
    (baseChange q r hr).symm (Z r m) = 1 ⊗ₜ[R] Z q m := by
  rw [Z_def, Z_def]
  exact TwistedMonoidAlgebra.baseChange_symm_of (factor q) (factor r)
    (map_factor q hr) (ofAdd m)

/-- Extension along the identity agrees with the left unit constraint. -/
@[simp] theorem baseChange_self : baseChange q q rfl = Algebra.TensorProduct.lid R _ :=
  TwistedMonoidAlgebra.baseChange_self (factor q)

/-- Extending twice agrees with direct extension along the scalar tower. -/
theorem baseChange_tower {T : Type*} [CommSemiring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (t : Tˣ) (ht : algebraMap S T (r : S) = (t : T)) :
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := T) (A₁ := T))
      (baseChange q r hr)).trans (baseChange r t ht) =
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S (Torus q) T).trans
        (baseChange q t (by rw [IsScalarTower.algebraMap_apply R S T, hr, ht])) :=
  TwistedMonoidAlgebra.baseChange_tower (factor q) (factor r)
    (map_factor q hr) (factor t) (map_factor r ht)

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
  TwistedMonoidAlgebra.mapRingHom (factor q) (factor r) φ (map_factor q hφ)

@[simp] theorem mapCoeffs_Z (m : ℤ × ℤ) :
    mapCoeffs q r φ hφ (Z q m) = Z r m := by
  rw [Z_def, Z_def]
  exact TwistedMonoidAlgebra.mapRingHom_of (factor q) (factor r) φ
    (map_factor q hφ) (ofAdd m)

/-- The coefficient map is semilinear over `φ`. Use this rule explicitly, as for
`QuantumTorus.mapRingHom_smul`: the underlying ring homomorphism does not record
the map between the scalar rings. -/
theorem mapCoeffs_smul (a : R) (x : Torus q) :
    mapCoeffs q r φ hφ (a • x) = φ a • mapCoeffs q r φ hφ x :=
  TwistedMonoidAlgebra.mapRingHom_smul (factor q) (factor r) φ
    (map_factor q hφ) a x

@[simp] theorem mapCoeffs_algebraMap (a : R) :
    mapCoeffs q r φ hφ (algebraMap R (Torus q) a) = algebraMap S (Torus r) (φ a) :=
  TwistedMonoidAlgebra.mapRingHom_algebraMap (factor q) (factor r) φ
    (map_factor q hφ) a

/-- Every coefficient of a finite expansion is transported by the coefficient map. -/
@[simp] theorem basis_repr_mapCoeffs (x : Torus q) (m : ℤ × ℤ) :
    (basis r).repr (mapCoeffs q r φ hφ x) m = φ ((basis q).repr x m) := by
  rw [basis_repr_apply, basis_repr_apply]
  exact TwistedMonoidAlgebra.repr_mapRingHom (factor q) (factor r) φ
    (map_factor q hφ) x (ofAdd m)

/-- A monomial comparison commutes with coefficient transport whenever the
normalizing scalars agree after transport. The target lattice and its pairing
are arbitrary, and the comparison need not be invertible. -/
theorem mapCoeffs_normalized {L : Type*} [AddCommGroup L]
    (Λ : LinearMap.BilinForm ℤ L) (e : ℤ × ℤ → L)
    {u : Rˣ} {v : Sˣ} (hu : φ (u : R) = (v : S))
    (f : Torus q →ₐ[R] QuantumTorus R L u Λ) (g : Torus r →ₐ[S] QuantumTorus S L v Λ)
    (c : ℤ × ℤ → R) (d : ℤ × ℤ → S)
    (hf : ∀ m, f (Z q m) = c m • QuantumTorus.monomial u Λ (e m))
    (hg : ∀ m, g (Z r m) = d m • QuantumTorus.monomial v Λ (e m))
    (hc : ∀ m, φ (c m) = d m) (x : Torus q) :
    g (mapCoeffs q r φ hφ x) = QuantumTorus.mapRingHom Λ φ hu (f x) := by
  have he : g.toRingHom.comp (mapCoeffs q r φ hφ) =
      (QuantumTorus.mapRingHom Λ φ hu).comp f.toRingHom := by
    apply ringHom_ext q
    · intro a
      simp
    · intro m
      simp [hf, hg, QuantumTorus.mapRingHom_smul, hc]
  exact DFunLike.congr_fun he x

/-- Comparison with the ordered model commutes with every coefficient map. -/
theorem mapCoeffs_ordered (x : Torus q) :
    orderedEquiv r (mapCoeffs q r φ hφ x) =
      QuantumTorus.mapRingHom ordered φ hφ (orderedEquiv q x) :=
  mapCoeffs_normalized q r φ hφ ordered id hφ
    (orderedEquiv q).toAlgHom (orderedEquiv r).toAlgHom
    (fun m ↦ ↑(q ^ weight m)) (fun m ↦ ↑(r ^ weight m))
    (orderedEquiv_Z q) (orderedEquiv_Z r) (fun _ ↦ Units.map_val_zpow hφ _) x

/-- Transport through the square-root comparison on the chosen root and its image. -/
theorem mapCoeffs_square (u : Rˣ) (hu : q = u ^ 2)
    (v : Sˣ) (hv : r = v ^ 2) (hφu : φ (u : R) = (v : S)) (x : Torus q) :
    squareEquiv r v hv (mapCoeffs q r φ hφ x) =
      QuantumTorus.mapRingHom skew φ hφu (squareEquiv q u hu x) :=
  mapCoeffs_normalized q r φ hφ skew id hφu
    (squareEquiv q u hu).toAlgHom (squareEquiv r v hv).toAlgHom
    (fun m ↦ ↑(u ^ (-ε m))) (fun m ↦ ↑(v ^ (-ε m)))
    (squareEquiv_Z q u hu) (squareEquiv_Z r v hv) (fun _ ↦ Units.map_val_zpow hφu _) x

/-- A pure tensor is evaluated by mapping coefficients, then scaling. -/
theorem baseChange_tmul {S : Type*} [CommSemiring S] [Algebra R S] (r : Sˣ)
    (hr : algebraMap R S (q : R) = (r : S)) (s : S) (x : Torus q) :
    baseChange q r hr (s ⊗ₜ[R] x) = s • mapCoeffs q r (algebraMap R S) hr x :=
  TwistedMonoidAlgebra.baseChange_tmul (factor q) (factor r)
    (map_factor q hr) s x

@[simp] theorem mapCoeffs_id : mapCoeffs q q (RingHom.id R) rfl = RingHom.id _ :=
  TwistedMonoidAlgebra.mapRingHom_id (factor q)

theorem mapCoeffs_comp (ψ : S →+* T) (hψ : ψ (r : S) = (t : T)) :
    (mapCoeffs r t ψ hψ).comp (mapCoeffs q r φ hφ) =
      mapCoeffs q t (ψ.comp φ) ((congrArg ψ hφ).trans hψ) :=
  TwistedMonoidAlgebra.mapRingHom_comp (factor q) (factor r) φ
    (map_factor q hφ) (factor t) ψ (map_factor r hψ)

theorem mapCoeffs_change (x : Torus q) :
    mapCoeffs q r φ hφ (change q e γ he x) =
      change r e ((Units.map φ.toMonoidHom).comp γ) he (mapCoeffs q r φ hφ x) := by
  rw [mapCoeffs, TwistedMonoidAlgebra.mapRingHom_apply,
    TwistedMonoidAlgebra.mapRingHom_apply]
  let _ := φ.toAlgebra
  exact DFunLike.congr_fun (baseChange_change q e he γ r hφ) (1 ⊗ₜ[R] x)

end QPainleve.IntegralTorus
