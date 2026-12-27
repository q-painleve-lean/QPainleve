/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice
public import Mathlib.Data.Matrix.Mul
import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded

/-!
# Diagonal operators on weighted lattices

The inverse coefficient multipliers need only be units in the allowed degrees.
-/

public section

open scoped LaurentSeries Matrix
open HahnSeries

namespace TauCeti.LaurentSeries

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
  {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- A map diagonal in the entry and Laurent degree is bijective on a
weighted lattice if every diagonal factor in its support range is a unit. -/
theorem bijective_weightedLattice_of_diagonal {ι : Type*} (w : ι → Γ) (c : Γ)
    (F : weightedLattice R V w c → weightedLattice R V w c) (d : ι → ℤ → R)
    (hF : ∀ (x : weightedLattice R V w c) i k,
      ((F x).val i).coeff k = d i k • (x.val i).coeff k)
    (hd : ∀ i (k : ℤ), c ≤ (k : Γ) + w i → IsUnit (d i k)) :
    Function.Bijective F := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    apply HahnSeries.ext
    funext k
    rcases lt_or_ge (k + w i) c with hk | hk
    · rw [(mem_weightedLattice_iff ..).mp x.property i k hk,
        (mem_weightedLattice_iff ..).mp y.property i k hk]
    apply (hd i k hk).smul_left_cancel.mp
    rw [← hF, ← hF, he]
  · intro y
    let x (i : ι) : HahnSeries ℤ V :=
      ⟨fun k ↦ (Ring.inverse (d i k)) • (y.val i).coeff k,
        (y.val i).isPWO_support.mono
          (Function.support_smul_subset_right (fun k ↦ Ring.inverse (d i k)) (y.val i).coeff)⟩
    have hx : x ∈ weightedLattice R V w c := by
      rw [mem_weightedLattice_iff]
      intro i k hk
      simp [x, (mem_weightedLattice_iff ..).mp y.property i k hk]
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    funext i
    apply HahnSeries.ext
    funext k
    rw [hF]
    change d i k • (Ring.inverse (d i k) • (y.val i).coeff k) = _
    rcases lt_or_ge (k + w i) c with hk | hk
    · simp [(mem_weightedLattice_iff ..).mp y.property i k hk]
    rw [← mul_smul, Ring.mul_inverse_cancel _ (hd i k hk), one_smul]

/-- A rectangular product adds the weight cutoffs. The intermediate offset
cancels even when the row and column offsets are arbitrary. -/
theorem mul_mem_weightedLattice {S ι κ μ : Type*} [Semiring S] [Fintype κ]
    {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
    (u : ι → Γ) (v : κ → Γ) (w : μ → Γ) {c d : Γ}
    {X : Matrix ι κ S⸨X⸩} {Y : Matrix κ μ S⸨X⸩}
    (hx : Function.uncurry X ∈ weightedLattice S S (fun p ↦ u p.1 - v p.2) c)
    (hy : Function.uncurry Y ∈ weightedLattice S S (fun p ↦ v p.1 - w p.2) d) :
    Function.uncurry (X * Y) ∈ weightedLattice S S (fun p ↦ u p.1 - w p.2) (c + d) := by
  simp only [mem_weightedLattice_iff_forall_mem_lattice] at hx hy ⊢
  rintro ⟨i, j⟩
  simp only [Function.uncurry, Matrix.mul_apply]
  apply Submodule.sum_mem
  intro t _
  apply lattice_antitone _ (mul_mem_lattice (hx (i, t)) (hy (t, j)))
  rw [show c + d - (u i - w j) = (c - (u i - v t)) + (d - (v t - w j)) by abel]
  exact Int.ceil_add_le ..

/-- The order bound on a single row adds to the common order bound on a vector.
Other rows may have unrelated bounds. -/
theorem mulVec_mem_lattice {R ι κ : Type*} [CommRing R] [Fintype κ]
    {A : Matrix ι κ R⸨X⸩} {v : κ → R⸨X⸩} {i : ι} {a b : ℤ}
    (hA : ∀ j, A i j ∈ lattice R R a) (hv : ∀ j, v j ∈ lattice R R b) :
    (A *ᵥ v) i ∈ lattice R R (a + b) := by
  exact mem_piLattice_iff.mp
    (mulVec_mem_piLattice (M := Matrix.of fun (_ : Unit) j ↦ A i j)
      (fun _ j ↦ hA j) (mem_piLattice_iff.mpr hv)) ()

end TauCeti.LaurentSeries
