/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Shift
public import QPainleve.Algebra.Module.Filtration.Shift
public import QPainleve.ToricQConnection.Filtration.Defs

/-!
# Integral shifts of affine toric filtrations

Reindex the steps by the same exponents as the translation of centers.
For shifts perpendicular to the normal class this preserves all the
rank conditions, including the absence of a comparison at rank zero.
-/

public section

open TauCeti.SplitTorus

namespace QPainleve.ToricQConnection

variable {ι : Type*} {R : Type*} [CommRing R]

/-- In a trivialization, the unnormalized center acts on grade n by
tᵢ qⁿ. The new center coordinate absorbs precisely the shift in grading. -/
theorem shiftSteps_scalar (h : ι → ℤ) {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : ι → ℤ → Submodule R M) {q : Rˣ} {t : ι → Rˣ} {Z : ι → Module.End R M}
    (hz : ∀ i (n : ℤ), ∀ x ∈ P i n, Z i x - (↑(t i * q ^ n) : R) • x ∈ P i (n + 1))
    (i : ι) (n : ℤ) (x : M) (hx : x ∈ shiftSteps h P i n) :
    Z i x - (↑(shiftCenters q h t i * q ^ n) : R) • x ∈ shiftSteps h P i (n + 1) := by
  have he : shiftCenters q h t i * q ^ n = t i * q ^ (n + h i) := by
    simp [zpow_add, mul_comm, mul_left_comm]
  rw [he, shiftSteps_apply, add_right_comm n 1]
  rw [shiftSteps_apply] at hx
  exact hz i _ x hx

section Affine

universe w

variable [Fintype ι] {M : Type*} [AddCommGroup M] [Module R M]

variable {Λ : Type*} {A : Λ → Module.End R M} {wgt : Λ → ι → ℤ}
  {Z : ι → Module.End R M} {d h : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
  {P : ι → ℤ → Submodule R M}

/-- Shifting perpendicular to the normal class leaves the window ranks unchanged. -/
theorem UniversalSteps.shift (hp : UniversalSteps.{w} d P) (hh : h ⬝ᵥ d = 0) :
    UniversalSteps.{w} d (shiftSteps h P) where
  antitone i := by
    intro j k he
    rw [shiftSteps_apply, shiftSteps_apply]
    exact hp.antitone i (add_le_add_left he _)
  injective i n := by
    rw [shiftSteps_apply]
    exact hp.injective i (n + h i)
  exhaustive i := by
    simp only [shiftSteps_apply]
    exact (Equiv.iSup_comp (g := P i) (Equiv.addRight (h i))).trans (hp.exhaustive i)
  separated S _ _ i := by
    simp only [shiftSteps_apply]
    exact (Equiv.iInf_comp (g := fun n ↦ (P i n).baseChange S) (Equiv.addRight (h i))).trans
      (hp.separated S i)
  windows S _ _ u := by
    simpa only [shiftSteps_apply, Pi.add_apply, add_dotProduct, hh, add_zero]
      using hp.windows S (u + h)

/-- Orthogonal shifts preserve all the affine filtration conditions, including
the comparison of positive intersections after arbitrary base change. -/
theorem HasToricFiltration.shift (hp : HasToricFiltration.{w} A wgt Z d q t P)
    (hh : h ⬝ᵥ d = 0) :
    HasToricFiltration.{w} A wgt Z d q (shiftCenters q h t) (shiftSteps h P) where
  __ := hp.toUniversalSteps.shift hh
  homogeneous l := shiftSteps_map h P (hp.homogeneous l)
  scalar := shiftSteps_scalar h P hp.scalar

/-- The filtered objects on a fixed module over two shifted center tuples
correspond by inverse reindexings. -/
def shiftEquiv (A : Λ → Module.End R M) (wgt : Λ → ι → ℤ)
    (Z : ι → Module.End R M) (q : Rˣ) (t : ι → Rˣ) (hh : h ⬝ᵥ d = 0) :
    {P // HasToricFiltration.{w} A wgt Z d q t P} ≃
    {P // HasToricFiltration.{w} A wgt Z d q (shiftCenters q h t) P} where
  toFun P := ⟨_, P.property.shift hh⟩
  invFun P := ⟨shiftSteps (-h) P.val, by
    simpa only [shiftCenters_add, neg_add_cancel, shiftCenters_zero] using
      P.property.shift (h := -h) (by rw [neg_dotProduct, hh, neg_zero])⟩
  left_inv P := Subtype.ext (by simp [shiftSteps_add])
  right_inv P := Subtype.ext (by simp [shiftSteps_add])

/-- On objects the forward equivalence translates the steps by `h`. -/
@[simp] theorem shiftEquiv_apply_coe (hh : h ⬝ᵥ d = 0)
    (F : {P // HasToricFiltration.{w} A wgt Z d q t P}) :
    (shiftEquiv A wgt Z q t hh F).val = shiftSteps h F.val := by rfl

/-- The inverse equivalence translates the steps by `-h`. -/
@[simp] theorem shiftEquiv_symm_apply_coe (hh : h ⬝ᵥ d = 0)
    (F : {P // HasToricFiltration.{w} A wgt Z d q (shiftCenters q h t) P}) :
    ((shiftEquiv A wgt Z q t hh).symm F).val = shiftSteps (-h) F.val := by rfl

end Affine

end QPainleve.ToricQConnection
