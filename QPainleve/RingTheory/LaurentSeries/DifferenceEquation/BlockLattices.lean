/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PositiveWeight
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic

/-!
# Lattice bijections for families of cyclic Hom blocks

For a pair of primitive slopes `a/m, b/n` write `δ = a/m - b/n`.
At depth `c` the local operator `T - 1` identifies the
lattice with the lattice of depth `c + min 0 δ`. Only pairs of equal slopes need
a non-resonance hypothesis, and only in the retained weights of the lattice.

The family theorem supplies the local hypothesis of
`LinearMap.coprodMapQH1Equiv` for the differential `(f,u) ↦ f - (1 - T)u`.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- On a primitive cyclic matrix block the signed difference `T - 1` identifies the two
deep lattices under non-resonance at equal slope. -/
theorem bijOn_cyclicMatrixShift_sub_id {m n : ℕ} [NeZero m] [NeZero n] {a b : ℤ}
    (ha : a.natAbs.Coprime m) (hb : b.natAbs.Coprime n) (u : ZMod m → Rˣ)
    (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ)
    (h : (a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
      IsUnit (↑((∏ i, u i) * (∏ j, v j)⁻¹ * q ^ d) - (1 : R))) :
    Set.BijOn (fun X ↦ cyclicMatrixShift a b u v q X - X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) := by
  let L := cyclicMatrixLattice R R m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))
  have hn : Set.BijOn (fun X : Matrix (ZMod m) (ZMod n) R⸨X⸩ ↦ -X) L L := by
    refine ⟨fun _ hx ↦ L.neg_mem hx, fun _ _ _ _ he ↦ neg_inj.mp he, ?_⟩
    intro y hy
    exact ⟨-y, L.neg_mem hy, neg_neg y⟩
  have hd : Set.BijOn (fun X ↦ X - cyclicMatrixShift a b u v q X)
      (cyclicMatrixLattice R R m n c) L := by
    unfold L
    by_cases he : (a : ℚ) / m = (b : ℚ) / n
    · obtain ⟨rfl, hmn⟩ := Rat.div_int_inj (a := a) (b := m) (c := b) (d := n)
        (by exact_mod_cast NeZero.pos m) (by exact_mod_cast NeZero.pos n)
        (by simpa using ha) (by simpa using hb) (by simpa using he)
      obtain rfl := Int.ofNat_injective hmn
      rw [sub_self, min_self, add_zero]
      exact bijOn_sub_cyclicMatrixShift_of_isUnit
        ((ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (by
          rw [isCoprime_comm, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
          exact ha)) u v q c (h rfl)
    apply (bijOn_matrix_of_block (bijOn_one_sub_cyclicBlockShift a b
      (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) he c)).congr
    intro X _
    simp only [cyclicMatrixShift_eq_curry, map_sub, LinearEquiv.apply_symm_apply]
  exact (hn.comp hd).congr fun _ _ ↦ neg_sub _ _

/-- For a collection of local Hom blocks, indexed for instance by an end and an
ordered pair of labels, the operator `T - 1` identifies the product lattices. The depth
may be chosen independently for every block. -/
theorem bijOn_piMap_cyclicMatrixShift_sub_id {ι : Type*} {m n : ι → ℕ}
    [∀ i, NeZero (m i)] [∀ i, NeZero (n i)] {a b : ι → ℤ}
    (ha : ∀ i, (a i).natAbs.Coprime (m i)) (hb : ∀ i, (b i).natAbs.Coprime (n i))
    (u : ∀ i, ZMod (m i) → Rˣ) (v : ∀ i, ZMod (n i) → Rˣ) (q : ι → Rˣ) (c : ι → ℚ)
    (h : ∀ i, (a i : ℚ) / m i = (b i : ℚ) / n i → ∀ d : ℤ, (m i : ℚ) * c i ≤ d →
      IsUnit (↑((∏ j, u i j) * (∏ j, v i j)⁻¹ * q i ^ d) - (1 : R))) :
    Set.BijOn (LinearMap.piMap fun i ↦
      (cyclicMatrixShift (a i) (b i) (u i) (v i) (q i)).toLinearMap - LinearMap.id)
      (Submodule.pi Set.univ fun i ↦ cyclicMatrixLattice R R (m i) (n i) (c i))
      (Submodule.pi Set.univ fun i ↦ cyclicMatrixLattice R R (m i) (n i)
        (c i + min 0 ((a i : ℚ) / m i - (b i : ℚ) / n i))) := by
  have hb' (i : ι) := bijOn_cyclicMatrixShift_sub_id (ha i) (hb i) (u i) (v i) (q i) (c i) (h i)
  refine ⟨fun _ hx i hi ↦ (hb' i).mapsTo (hx i hi), ?_, ?_⟩
  · intro X hX Y hY he
    exact funext fun i ↦ (hb' i).injOn (hX i trivial) (hY i trivial) (congrFun he i)
  intro Y hY
  choose X hx he using fun i ↦ (hb' i).surjOn (hY i trivial)
  exact ⟨X, fun i _ ↦ hx i, funext he⟩

end TauCeti.LaurentSeries
