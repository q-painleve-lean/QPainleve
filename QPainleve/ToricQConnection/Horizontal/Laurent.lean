/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Horizontal.Presentation
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import QPainleve.RingTheory.Pure.Polynomial
import QPainleve.RingTheory.Pure.ScalarAction
import QPainleve.RingTheory.Pure.Localization
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import Mathlib.RingTheory.Flat.Localization

/-! # Finite horizontal equations with Laurent polynomial coefficients -/

public section

open TensorProduct Module LaurentPolynomial TauCeti
open scoped LaurentPolynomial Polynomial

universe u

variable {R P Q M M' N L Z : Type*} [CommRing R] [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    [AddCommMonoid M'] [Module R M'] [SMul R[T;T⁻¹] M']
    [AddCommMonoid N] [Module R N] [SMul R[T;T⁻¹] N]
    [AddCommMonoid L] [Module R L] [Module R[T;T⁻¹] L] [IsScalarTower R R[T;T⁻¹] L]
    [AddCommGroup Z] [Module R Z] [Module R[T;T⁻¹] Z] [IsScalarTower R R[T;T⁻¹] Z]

local notation "X₁" => (T 1 : R[T;T⁻¹])

/-- For Laurent modules, assume the difference of the composites has finitely
generated image. It suffices to check compatibility with the coordinate
and its rescaling. If the pole polynomial has unit content,
localization stays injective after arbitrary base change. Thus one finite
list of equations cuts out horizontal maps over all test algebras. -/
theorem Polynomial.exists_prod_baseChange_apply_eq_zero_iff_horizontal_laurent
    [Module.Finite R[T;T⁻¹] M] [Module.Projective R[T;T⁻¹] L]
    (p : R[X]) (hp : p.contentIdeal = ⊤)
    (j : L →ₗ[R[T;T⁻¹]] Z) [IsLocalizedModule (Submonoid.powers p.toLaurent) j]
    (d : P →ₗ[R] Q) (b : P →ₗ[R] M →ₗ[R] N) (c : P →ₗ[R] M' →ₗ[R] Z)
    (F : M →ₗ[R] M') (G : N →ₗ[R] Z)
    [Module.Finite R (b.compr₂ G - c.compl₁₂ LinearMap.id F).range]
    (q : Rˣ)
    (hb : ∀ v x, b v (X₁ • x) = X₁ • b v x)
    (hc : ∀ v x, c v (X₁ • F x) = X₁ • c v (F x))
    (hF : ∀ x, F (X₁ • x) = (q : R) • X₁ • F x)
    (hG : ∀ v x, G (X₁ • b v x) = (q : R) • X₁ • G (b v x)) :
    ∃ (n : ℕ) (δ : P →ₗ[R] Fin n → R), ∀ (S : Type u) [CommRing S] [Algebra R S]
      (z : S ⊗[R] P), (d.prod δ).baseChange S z = 0 ↔
        d.baseChange S z = 0 ∧
        (G.baseChange S).comp (b.baseChange₂ S z) = (c.baseChange₂ S z).comp (F.baseChange S) := by
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup R
  have : Module.Projective R L := Module.Projective.trans R R[T;T⁻¹] L
  have hj : (j.restrictScalars R).IsPure := by
    rw [IsLocalizedModule.isPure_away_iff p.toLaurent j]
    apply LinearMap.IsPure.lsmul_of_flat
    have : Module.Flat R[X] R[T;T⁻¹] := IsLocalization.flat _ (Submonoid.powers Polynomial.X)
    have h := (Polynomial.isPure_lsmul_iff_contentIdeal_eq_top p).mpr hp
    have he : Algebra.lsmul R R R[T;T⁻¹] p.toLaurent = Algebra.lsmul R R R[T;T⁻¹] p := by
      refine LinearMap.ext fun x ↦ ?_
      rw [← algebraMap_eq_toLaurent, Algebra.lsmul_apply, Algebra.lsmul_apply, algebraMap_smul]
    rw [he]
    exact h.lsmul_of_flat
  refine (Submonoid.powers p.toLaurent).exists_prod_baseChange_apply_eq_zero_iff_horizontal
    j hj d b c F G (rescale R q) fun v ↦ ?_
  let f := G.comp (b v) - (c v).comp F
  apply f.map_smul_of_map_T_one_smul (rescale R q)
  intro x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, hb, hG, hF,
    map_smul, hc, rescale_T, zpow_one, mul_smul, laurentPolynomialC_smul, smul_sub]
