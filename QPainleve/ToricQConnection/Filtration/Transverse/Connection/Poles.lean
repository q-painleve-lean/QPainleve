/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.ConnectionPoles
import QPainleve.ToricQConnection.Filtration.Transverse.ChartOrder

/-!
# Exact pole orders of the transverse difference connection

At each end the connection and the linearization have opposite signed
bounds. A row with zero initial grade contributes no bound. These tests are
independent of the cut and require no reducedness or field hypothesis.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "L(" e ")" => transverseLattices ha hex hD hq he hu hf hp hx hb e
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "F" => AlgHom.projectionShift a hy
local notation "E(" e ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb e)
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "σE" => Functor.obj (pullback (Iso.hom (qShift R q))) E(c)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

local notation "A" => transverseConnection ha hex hD hq he hu hf hp hx hb c hy
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

variable (r s : ℤ)

/-- The connection extends uniquely from the twist by `-r[0] - s[∞]` exactly
when every nonzero row satisfies the indicated upper bound on its shift. -/
theorem existsUnique_appₗ_eq_transverseConnection_comp_untwistOnTorus_iff :
    (∃! φ : E(c) ⊗ 𝒪(-r + -s) ⟶ σE, φ.appₗ U =
      (A).toLinearMap ∘ₗ (untwistOnTorus R E(c) (-r) (-s)).toLinearMap) ↔
      (∀ i, 0 < x (v i) → P i 0 ≠ P i 1 → y (v i) ≤ r * x (v i)) ∧
      (∀ i, x (v i) < 0 → P i 0 ≠ P i 1 → y (v i) ≤ s * (-x (v i))) := by
  let := act
  rw [transverseConnection_def,
    PolynomialLattices.existsUnique_appₗ_eq_gluedConnection_comp_untwistOnTorus_iff,
    mapsTo_transverseLattices_chart_image_projectionShift_iff,
    mapsTo_transverseLattices_chart_image_projectionShift_iff]
  simp only [ite_true, one_ne_zero, ite_false, fun i ↦ (he i).le_iff (hu i) (ha i),
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, neg_neg, neg_mul, mul_neg]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> intro i hi hn
  all_goals first | have := h₀ i hi hn; omega | have := h₁ i hi hn; omega

/-- For the inverse connection the same test uses the opposite shift. -/
theorem existsUnique_appₗ_eq_transverseConnection_symm_comp_untwistOnTorus_iff :
    (∃! φ : σE ⊗ 𝒪(-r + -s) ⟶ E(c), φ.appₗ U =
      (A).symm.toLinearMap ∘ₗ (untwistOnTorus R σE (-r) (-s)).toLinearMap) ↔
      (∀ i, 0 < x (v i) → P i 0 ≠ P i 1 → -y (v i) ≤ r * x (v i)) ∧
      (∀ i, x (v i) < 0 → P i 0 ≠ P i 1 → -y (v i) ≤ s * (-x (v i))) := by
  let := act
  have heq : (A).symm.toLinearMap = L(c).gluedLinearization L(c) F :=
    LinearMap.ext (transverseConnection_symm_apply ha hex hD hq he hu hf hp hx hb c hy)
  rw [heq, PolynomialLattices.existsUnique_appₗ_eq_gluedLinearization_comp_untwistOnTorus_iff,
    mapsTo_image_projectionShift_transverseLattices_chart_iff,
    mapsTo_image_projectionShift_transverseLattices_chart_iff]
  simp only [ite_true, one_ne_zero, ite_false, fun i ↦ (he i).le_iff (hu i) (ha i),
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul, mul_neg]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> intro i hi hn
  all_goals first | have := h₀ i hi hn; omega | have := h₁ i hi hn; omega

/-- Simultaneous two-sided bound, with independent orders at zero and infinity.
This uses the absolute shift, with no division or rounding convention. -/
theorem existsUnique_transverseConnection_and_symm_iff :
    ((∃! φ : E(c) ⊗ 𝒪(-r + -s) ⟶ σE, φ.appₗ U =
        (A).toLinearMap ∘ₗ (untwistOnTorus R E(c) (-r) (-s)).toLinearMap) ∧
      (∃! φ : σE ⊗ 𝒪(-r + -s) ⟶ E(c), φ.appₗ U =
        (A).symm.toLinearMap ∘ₗ (untwistOnTorus R σE (-r) (-s)).toLinearMap)) ↔
      ∀ i, P i 0 ≠ P i 1 → |y (v i)| ≤ (if 0 < x (v i) then r else s) * |x (v i)| := by
  rw [existsUnique_appₗ_eq_transverseConnection_comp_untwistOnTorus_iff,
    existsUnique_appₗ_eq_transverseConnection_symm_comp_untwistOnTorus_iff]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, k₀, k₁⟩ i hi
    rcases (hb i).lt_or_gt with h | h
    · rw [ite_eq_right h.not_gt, abs_of_neg h, abs_le]
      exact ⟨neg_le.mp (k₁ i h hi), h₁ i h hi⟩
    · rw [ite_eq_left h, abs_of_pos h, abs_le]
      exact ⟨neg_le.mp (k₀ i h hi), h₀ i h hi⟩
  · intro hn
    have h₀ (i) (hi : 0 < x (v i)) (hp : P i 0 ≠ P i 1) : |y (v i)| ≤ r * x (v i) := by
      simpa only [ite_eq_left hi, abs_of_pos hi] using hn i hp
    have h₁ (i) (hi : x (v i) < 0) (hp : P i 0 ≠ P i 1) : |y (v i)| ≤ s * (-x (v i)) := by
      simpa only [ite_eq_right hi.not_gt, abs_of_neg hi] using hn i hp
    exact ⟨⟨fun i hi hp ↦ (le_abs_self _).trans (h₀ i hi hp),
      fun i hi hp ↦ (le_abs_self _).trans (h₁ i hi hp)⟩,
      fun i hi hp ↦ (neg_le_abs _).trans (h₀ i hi hp),
      fun i hi hp ↦ (neg_le_abs _).trans (h₁ i hi hp)⟩

local notation "σB(" b ")" => Functor.obj (pullback (Iso.hom (qShift R q))) E(b)
local notation "B(" b ")" => transverseConnection ha hex hD hq he hu hf hp hx hb b hy

/-- A single nonnegative pole bound works for every cut in both directions. -/
theorem exists_uniform_transverseConnection_pole_bound :
    ∃ n : ℕ, ∀ c : ι → ℤ,
      (∃! φ : E(c) ⊗ 𝒪(-(n : ℤ) + -n) ⟶ σB(c), φ.appₗ U =
        B(c).toLinearMap ∘ₗ (untwistOnTorus R E(c) (-n) (-n)).toLinearMap) ∧
      (∃! φ : σB(c) ⊗ 𝒪(-(n : ℤ) + -n) ⟶ E(c), φ.appₗ U =
        B(c).symm.toLinearMap ∘ₗ (untwistOnTorus R σB(c) (-n) (-n)).toLinearMap) := by
  obtain ⟨n, hn⟩ := (Set.finite_range fun i ↦ (y (v i)).natAbs).bddAbove
  refine ⟨n, fun b ↦ ?_⟩
  rw [existsUnique_transverseConnection_and_symm_iff]
  intro i _
  rw [ite_self]
  have hi : (y (v i)).natAbs ≤ n := hn (Set.mem_range_self i)
  have hx : 1 ≤ |x (v i)| := Int.add_one_le_of_lt (abs_pos.mpr (hb i))
  rw [← Int.natCast_natAbs]
  exact (Int.ofNat_le.mpr hi).trans (le_mul_of_one_le_right (Int.natCast_nonneg n) hx)

end QPainleve.IntegralTorus
