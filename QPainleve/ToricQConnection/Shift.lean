/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Shift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Integral shifts of affine toric filtrations

Reindex the steps by the same exponents as the translation of centers.
For shifts perpendicular to the normal class this preserves all the
rank conditions, including the absence of a comparison at rank zero.
-/

public section

namespace QPainleve.ToricQConnection

variable {ι : Type*} {R : Type*} [CommRing R]

section Steps

variable {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- Reindex the filtration at i by the corresponding component of the shift. -/
@[expose] def shiftSteps {α : Type*} (h : ι → ℤ) (P : ι → ℤ → α) : ι → ℤ → α :=
  fun i k ↦ P i (k + h i)

variable (h k : ι → ℤ) {α : Type*} (P : ι → ℤ → α)

@[simp] theorem shiftSteps_zero : shiftSteps 0 P = P := by
  funext i n
  simp [shiftSteps]

theorem shiftSteps_add : shiftSteps (h + k) P = shiftSteps h (shiftSteps k P) := by
  funext i n
  simp [shiftSteps, add_assoc]

/-- A fixed homogeneous action has the same degrees after any reindexing. -/
theorem shiftSteps_map (P : ι → ℤ → Submodule R M) {A : Module.End R M} {w : ι → ℤ}
    (ha : ∀ i n, (P i n).map A = P i (n + w i)) (i : ι) (n : ℤ) :
    (shiftSteps h P i n).map A = shiftSteps h P i (n + w i) := by
  rw [shiftSteps, ha, add_right_comm, shiftSteps]

/-- In a trivialization, the unnormalized center acts on grade n by
tᵢ qⁿ. The new center coordinate absorbs precisely the shift in grading. -/
theorem shiftSteps_scalar {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : ι → ℤ → Submodule R M) {q : Rˣ} {t : ι → Rˣ} {Z : ι → Module.End R M}
    (hz : ∀ i (n : ℤ), ∀ x ∈ P i n, Z i x - (↑(t i * q ^ n) : R) • x ∈ P i (n + 1))
    (i : ι) (n : ℤ) (x : M) (hx : x ∈ shiftSteps h P i n) :
    Z i x - (↑(shiftCenters q h t i * q ^ n) : R) • x ∈ shiftSteps h P i (n + 1) := by
  have he : shiftCenters q h t i * q ^ n = t i * q ^ (n + h i) := by
    simp [shiftCenters, zpow_add, mul_comm, mul_left_comm]
  rw [he, shiftSteps, add_right_comm n 1]
  exact hz i _ x hx

/-- Shift commutes with the image of scalar extension. -/
theorem shiftSteps_baseChange {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (P : ι → ℤ → Submodule R M) (S : Type*) [Semiring S] [Algebra R S] :
    shiftSteps h (fun i n ↦ (P i n).baseChange S) =
      fun i n ↦ (shiftSteps h P i n).baseChange S := by rfl

/-- The same linear map carries every step onto its counterpart after
translation precisely when it did so before translation. In particular
shifting acts identically on the underlying module isomorphisms. -/
theorem map_shiftSteps_iff {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] {P : ι → ℤ → Submodule R M}
    (h : ι → ℤ) (f : M →ₗ[R] M') (Q : ι → ℤ → Submodule R M') :
    (∀ i n, (shiftSteps h P i n).map f = shiftSteps h Q i n) ↔
      ∀ i n, (P i n).map f = Q i n := by
  constructor
  · intro hm i n
    simpa [shiftSteps] using hm i (n - h i)
  · exact fun hm i n ↦ hm i (n + h i)

end Steps

section Affine

universe w

variable [Fintype ι] {M : Type*} [AddCommGroup M] [Module R M]

/-- At Euler characteristic zero no comparison with the old intersection
is imposed. Otherwise use the intersection recomputed over S. -/
structure WindowCondition (S : Type*) [CommRing S] [Algebra R S] (χ : ℤ)
    (U : ι → Submodule R M) : Prop where
  finite : 0 < χ → Module.Finite R (↥(⨅ i, U i))
  projective : 0 < χ → Module.Projective R (↥(⨅ i, U i))
  rank : 0 < χ → ∀ p : PrimeSpectrum R,
    Module.rankAtStalk (↥(⨅ i, U i)) p = χ.toNat
  injective : 0 < χ → Function.Injective ((⨅ i, U i).subtype.baseChange S)
  comparison : 0 < χ → (⨅ i, U i).baseChange S = ⨅ i, (U i).baseChange S
  vanish : χ < 0 → (⨅ i, (U i).baseChange S) = ⊥

/-- Conditions on a filtration of a fixed module with given homogeneous
operators and center operators, in a trivialization over an affine base.
Relations between operators are independent of these filtration conditions. -/
structure HasToricFiltration {Λ : Type*} (A : Λ → Module.End R M) (wgt : Λ → ι → ℤ)
    (Z : ι → Module.End R M) (d : ι → ℤ) (q : Rˣ) (t : ι → Rˣ)
    (P : ι → ℤ → Submodule R M) : Prop where
  antitone : ∀ i, Antitone (P i)
  injective : ∀ (S : Type w) [CommRing S] [Algebra R S] i n,
    Function.Injective ((P i n).subtype.baseChange S)
  exhaustive : ∀ (S : Type w) [CommRing S] [Algebra R S] i,
    (⨆ n, (P i n).baseChange S) = ⊤
  separated : ∀ (S : Type w) [CommRing S] [Algebra R S] i,
    (⨅ n, (P i n).baseChange S) = ⊥
  homogeneous : ∀ l i n, (P i n).map (A l) = P i (n + wgt l i)
  scalar : ∀ i (n : ℤ), ∀ x ∈ P i n, Z i x - (↑(t i * q ^ n) : R) • x ∈ P i (n + 1)
  windows : ∀ (S : Type w) [CommRing S] [Algebra R S] (u : ι → ℤ),
    WindowCondition S (1 - u ⬝ᵥ d) (fun i ↦ P i (u i))

variable {Λ : Type*} {A : Λ → Module.End R M} {wgt : Λ → ι → ℤ}
  {Z : ι → Module.End R M} {d h : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
  {P : ι → ℤ → Submodule R M}

/-- Orthogonal shifts preserve all the affine filtration conditions, including
the comparison of positive intersections after arbitrary base change. -/
theorem HasToricFiltration.shift (hp : HasToricFiltration.{w} A wgt Z d q t P)
    (hh : h ⬝ᵥ d = 0) :
    HasToricFiltration.{w} A wgt Z d q (shiftCenters q h t) (shiftSteps h P) where
  antitone i := fun _ _ he ↦ hp.antitone i (add_le_add_left he _)
  injective S _ _ i n := hp.injective S i (n + h i)
  exhaustive S _ _ i :=
    (Equiv.iSup_comp (g := fun n ↦ (P i n).baseChange S) (Equiv.addRight (h i))).trans
      (hp.exhaustive S i)
  separated S _ _ i :=
    (Equiv.iInf_comp (g := fun n ↦ (P i n).baseChange S) (Equiv.addRight (h i))).trans
      (hp.separated S i)
  homogeneous l := shiftSteps_map h P (hp.homogeneous l)
  scalar := shiftSteps_scalar h P hp.scalar
  windows S _ _ u := by
    simpa only [shiftSteps, Pi.add_apply, add_dotProduct, hh, add_zero] using hp.windows S (u + h)

/-- The filtered objects on a fixed module over two shifted center tuples
correspond by inverse reindexings. -/
@[expose, simps! apply_coe symm_apply_coe]
def shiftEquiv (A : Λ → Module.End R M) (wgt : Λ → ι → ℤ)
    (Z : ι → Module.End R M) (q : Rˣ) (t : ι → Rˣ) (hh : h ⬝ᵥ d = 0) :
    {P // HasToricFiltration.{w} A wgt Z d q t P} ≃
    {P // HasToricFiltration.{w} A wgt Z d q (shiftCenters q h t) P} where
  toFun P := ⟨_, P.property.shift hh⟩
  invFun P := ⟨shiftSteps (-h) P.val, by
    simpa only [← shiftCenters_add, neg_add_cancel, shiftCenters_zero] using
      P.property.shift (h := -h) (by rw [neg_dotProduct, hh, neg_zero])⟩
  left_inv P := Subtype.ext (by simp [← shiftSteps_add])
  right_inv P := Subtype.ext (by simp [← shiftSteps_add])

end Affine

end QPainleve.ToricQConnection
