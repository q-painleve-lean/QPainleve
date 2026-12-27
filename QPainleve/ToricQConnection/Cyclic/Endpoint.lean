/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Cyclic.Row
public import QPainleve.ToricQConnection.Cyclic.Degree
import QPainleve.ToricQConnection.Cyclic.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Endpoint orders of a cyclic determinant

Stack cyclic blocks of arbitrary ranks and multiplicities. A constant change of
basis on each multiplicity space controls all columns at once and costs a unit
in the determinant. The slope spread accounts for every possible assignment of
columns to the different blocks.
-/

public noncomputable section

open scoped LaurentSeries
open TauCeti.LaurentSeries QPainleve.LaurentSeries Finset

namespace QPainleve.ToricQConnection

variable {B : Type*} {r : ℕ} (m w : B → ℕ)
    [∀ b, NeZero (m b)] (e : Fin r ≃ Σ b, Fin (m b) × Fin (w b))
    (a : B → ℤ)

section Columns

variable {K : Type*} [CommSemiring K] (u : ∀ b, ZMod (m b) → Kˣ) (q : B → Kˣ)
    (X : ∀ b, Matrix (ZMod (m b)) (Fin (w b)) K⸨X⸩)

/-- The columns of the first `r` iterates of one section in a sum of cyclic
Laurent blocks. Each block has its own ramification, multiplicity and shift. -/
def cyclicColumns : Matrix (Fin r) (Fin r) K⸨X⸩ :=
  Matrix.of fun i j ↦
    let b := (e i).1
    ((fun Y ↦ cyclicMonomialMatrix (a b) (u b) * Y.map (rescale (q b)))^[j.val]
      (X b)) (e i).2.1.val (e i).2.2

@[simp] theorem cyclicColumns_apply_symm
    (p : Σ b, Fin (m b) × Fin (w b)) (j : Fin r) :
    cyclicColumns m w e a u q X (e.symm p) j =
      ((fun Y ↦ cyclicMonomialMatrix (a p.1) (u p.1) * Y.map (rescale (q p.1)))^[j.val]
        (X p.1)) p.2.1.val p.2.2 := by
  unfold cyclicColumns
  rw [Matrix.of_apply]
  exact congrArg (fun z : Σ b, Fin (m b) × Fin (w b) ↦
    ((fun Y ↦ cyclicMonomialMatrix (a z.1) (u z.1) * Y.map (rescale (q z.1)))^[j.val]
      (X z.1)) z.2.1.val z.2.2) (e.apply_symm_apply p)

end Columns

variable {K : Type*} [Field K] (u : ∀ b, ZMod (m b) → Kˣ) (q : B → Kˣ)
    (X : ∀ b, Matrix (ZMod (m b)) (Fin (w b)) K⸨X⸩)

/-- The lattice bound at a ramified endpoint for the actual cyclic determinant,
before adapting the multiplicity bases. The slope list `p` includes each
block once for every residue and copy, in any order supplied by `e`.
The cutoffs `H = 0` and `H = 1` correspond to the origin and the twist
by minus infinity. -/
theorem det_cyclicColumns_mem_lattice [Fintype B] (H : B → ℤ)
    (hx : ∀ b i j, X b i j ∈ lattice K K (H b)) (p : ℕ → ℚ)
    (hp : ∀ i : Fin r, p i = (a (e i).1 : ℚ) / m (e i).1) :
    (cyclicColumns m w e a u q X).det ∈ lattice K K
      ⌈(∑ b, ((w b : ℚ) * (m b * (H b : ℚ)) + w b * (w b - (m b : ℚ)) / 2)) +
        ((r - 1 : ℚ) * ∑ i ∈ range r, p i - slopeSpread r p) / 2⌉ := by
  choose D hD using fun b ↦ exists_basis_cyclicRow_bound (a b) (u b) (q b) (X b) (H b) (hx b)
  let c (b : B) : (Fin (m b) × Fin (w b) → K) ≃ₗ[K] (Fin (m b) × Fin (w b) → K) :=
    let curry := LinearEquiv.curry K K (Fin (m b)) (Fin (w b))
    curry.trans <| (LinearEquiv.piCongrRight fun _ ↦ (D b).equivFun).trans curry.symm
  let f := (LinearEquiv.funCongrLeft K K e.symm).trans
    (LinearEquiv.piCurry K fun b (_ : Fin (m b) × Fin (w b)) ↦ K)
  let E := f.trans ((LinearEquiv.piCongrRight c).trans f.symm)
  obtain ⟨A, hA, hd⟩ := exists_matrix_of_coeff_change (cyclicColumns m w e a u q X) E
  apply (hd _).mp
  apply det_mem_lattice_of_cyclicRows m w e A (fun b ↦ m b * (H b : ℚ))
    (fun b j ↦ (j.val : ℚ) * ((a b : ℚ) / m b))
  · intro i j
    rw [mem_lattice_iff]
    intro k hk
    rw [hA]
    have h := hD (e i).1 j.val (e i).2.1.val (e i).2.2 k
    change (D (e i).1).repr (fun l ↦
      (cyclicColumns m w e a u q X (e.symm ⟨(e i).1, (e i).2.1, l⟩) j).coeff k)
        (e i).2.2 = 0
    simp only [cyclicColumns_apply_symm]
    apply h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (e i).2.1.isLt]
    exact (Int.lt_ceil.mp hk).trans_eq (by
      have hm : (0 : ℚ) < m (e i).1 := by exact_mod_cast NeZero.pos _
      field_simp
      ring)
  · intro σ
    rw [div_le_iff₀ (by decide : (0 : ℚ) < 2), mul_comm _ 2]
    simpa only [hp] using sub_slopeSpread_le_perm r p σ

end QPainleve.ToricQConnection
