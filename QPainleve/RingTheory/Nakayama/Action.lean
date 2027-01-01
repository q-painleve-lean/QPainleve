/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Nakayama

/-! # Generation from approximation along a contracting action -/

public section

open scoped Pointwise

namespace Submodule

/-- An invariant submodule approximating a finite module modulo one step spans it
after extending scalars if some power of the step lands in the Jacobson multiple.
The step need only act on the underlying module over the smaller ring. -/
theorem FG.le_span_of_le_smul_sup {R B M G : Type*} [Semiring R] [CommRing B]
    [AddCommGroup M] [Module R M] [Module B M] [SMul R B] [IsScalarTower R B M]
    [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    {L : Submodule B M} {P : Submodule R M} {g : G} {m : ℕ} (hL : L.FG)
    (hd : L.restrictScalars R ≤ g • L.restrictScalars R ⊔ P) (hs : g • P ≤ P)
    (hp : g ^ m • L.restrictScalars R ≤ (Ring.jacobson B • L).restrictScalars R) :
    L ≤ span B (P : Set M) := by
  have ha (k : ℕ) : L.restrictScalars R ≤ g ^ k • L.restrictScalars R ⊔ P := by
    induction k with
    | zero => simpa only [pow_zero, one_smul] using
        (le_sup_left : L.restrictScalars R ≤ L.restrictScalars R ⊔ P)
    | succ k ih =>
      have h := smul_mono_right g ih
      rw [smul_sup', ← mul_smul, ← pow_succ'] at h
      exact hd.trans (sup_le (h.trans (sup_le_sup_left hs _)) le_sup_right)
  refine le_of_le_smul_of_le_jacobson hL le_rfl ?_
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp (ha m hx)
  exact mem_sup.mpr ⟨z, subset_span hz, y, hp hy, add_comm _ _⟩

end Submodule
