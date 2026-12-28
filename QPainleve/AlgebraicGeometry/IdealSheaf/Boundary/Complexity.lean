/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Primes
public import TauCeti.AlgebraicGeometry.LineBundle.Class

import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Boundary complexity

The boundary complexity is defined when the Picard rank and the number of boundary
primes are both finite. Keeping each as a cardinal avoids assigning a value to an
infinite rank or an infinite set of primes.
It depends only on the support of the ideal sheaf and is invariant under scheme isomorphisms.
-/

public section

open Cardinal CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme}

/-- A boundary has complexity `q` if its Picard rank `r` and number of prime components
`n` are finite and `q = r + 2 - n`. Finite rank suffices even for a Picard group that
is not finitely generated. -/
def HasBoundaryComplexity (D : X.IdealSheafData) (q : ℤ) : Prop :=
  ∃ r n : ℕ, Module.rank ℤ (Additive (LineBundleClass X)) = r ∧
    #D.boundaryPrimes = n ∧ q = (r : ℤ) + 2 - n

/-- An integer complexity recovers the usual numerical formula. -/
theorem HasBoundaryComplexity.eq {D : X.IdealSheafData} {q : ℤ}
    (h : D.HasBoundaryComplexity q) :
    q = (Module.finrank ℤ (Additive (LineBundleClass X)) : ℤ) + 2 - D.boundaryPrimes.ncard := by
  obtain ⟨r, n, hr, hn, rfl⟩ := h
  rw [Module.finrank_eq_of_rank_eq hr, ← Nat.card_coe_set_eq, ← toNat_mk, hn, toNat_natCast]

/-- The complexity, when defined, is unique. -/
theorem HasBoundaryComplexity.unique {D : X.IdealSheafData} {q q' : ℤ}
    (h : D.HasBoundaryComplexity q) (h' : D.HasBoundaryComplexity q') : q = q' :=
  h.eq.trans h'.eq.symm

/-- The exact domain of the numerical invariant. -/
theorem exists_hasBoundaryComplexity_iff (D : X.IdealSheafData) :
    (∃ q, D.HasBoundaryComplexity q) ↔
      Module.rank ℤ (Additive (LineBundleClass X)) < ℵ₀ ∧ D.boundaryPrimes.Finite := by
  rw [← Set.finite_coe_iff, ← mk_lt_aleph0_iff]
  constructor
  · rintro ⟨_, r, n, hr, hn, _⟩
    rw [hr, hn]
    exact ⟨natCast_lt_aleph0, natCast_lt_aleph0⟩
  · rintro ⟨hr, hn⟩
    exact ⟨_, _, _, (cast_toNat_of_lt_aleph0 hr).symm, (cast_toNat_of_lt_aleph0 hn).symm, rfl⟩

/-- Compute complexity by checking the two finiteness conditions separately. -/
theorem hasBoundaryComplexity_iff {D : X.IdealSheafData} {q : ℤ} :
    D.HasBoundaryComplexity q ↔
      Module.rank ℤ (Additive (LineBundleClass X)) < ℵ₀ ∧ D.boundaryPrimes.Finite ∧
        q = (Module.finrank ℤ (Additive (LineBundleClass X)) : ℤ) + 2 - D.boundaryPrimes.ncard := by
  rw [← and_assoc, ← exists_hasBoundaryComplexity_iff]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, h.eq⟩, fun ⟨⟨_, hz⟩, h⟩ ↦ (hz.eq.trans h.symm) ▸ hz⟩

/-- For a finitely generated Picard group it suffices to check finiteness of the primes. -/
theorem hasBoundaryComplexity_iff_of_finite [Module.Finite ℤ (Additive (LineBundleClass X))]
    {D : X.IdealSheafData} (hD : D.boundaryPrimes.Finite) {q : ℤ} :
    D.HasBoundaryComplexity q ↔
      q = (Module.finrank ℤ (Additive (LineBundleClass X)) : ℤ) + 2 - D.boundaryPrimes.ncard := by
  rw [hasBoundaryComplexity_iff, and_iff_right (Module.rank_lt_aleph0 _ _), and_iff_right hD]

/-- Complexity depends only on the support of the boundary. -/
theorem hasBoundaryComplexity_eq_of_support_eq {D E : X.IdealSheafData}
    (h : D.support = E.support) : D.HasBoundaryComplexity = E.HasBoundaryComplexity := by
  funext q
  unfold HasBoundaryComplexity
  rw [boundaryPrimes_eq_of_support_eq h]

/-- Passing to the reduced boundary leaves the complexity unchanged. -/
@[simp]
theorem hasBoundaryComplexity_radical (D : X.IdealSheafData) :
    D.radical.HasBoundaryComplexity = D.HasBoundaryComplexity :=
  hasBoundaryComplexity_eq_of_support_eq (support_radical D)

universe u v

private theorem eq_natCast_iff_of_lift_eq {a : Cardinal.{u}} {b : Cardinal.{v}}
    (h : lift.{v} a = lift.{u} b) (n : ℕ) : a = n ↔ b = n := by
  rw [← lift_eq_natCast_iff.{u, v}, h, lift_eq_natCast_iff]

/-- A Picard equivalence and a bijection of boundary components preserve complexity. -/
theorem hasBoundaryComplexity_eq_of_picardEquiv (D : X.IdealSheafData) {E : Y.IdealSheafData}
    (e : Additive (LineBundleClass X) ≃ₗ[ℤ] Additive (LineBundleClass Y))
    (σ : D.boundaryPrimes ≃ E.boundaryPrimes) :
    D.HasBoundaryComplexity = E.HasBoundaryComplexity := by
  funext q
  unfold HasBoundaryComplexity
  simp only [eq_natCast_iff_of_lift_eq e.lift_rank_eq,
    eq_natCast_iff_of_lift_eq (lift_mk_eq'.mpr ⟨σ⟩)]

/-- Pullback along a scheme isomorphism preserves complexity. -/
@[simp]
theorem hasBoundaryComplexity_comap_iso (e : X ≅ Y) (D : Y.IdealSheafData) :
    (D.comap e.hom).HasBoundaryComplexity = D.HasBoundaryComplexity :=
  (D.comap e.hom).hasBoundaryComplexity_eq_of_picardEquiv
    (LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv.symm
    (D.boundaryPrimesEquivOfIso e)

end AlgebraicGeometry.Scheme.IdealSheafData
