/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Nakayama
import QPainleve.Algebra.Module.Submodule.Pointwise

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
  have ha := le_sup_pow_smul_of_smul_le hs (by rwa [sup_comm]) m
  refine le_of_le_smul_of_le_jacobson hL le_rfl ?_
  intro x hx
  obtain ⟨z, hz, y, hy, rfl⟩ := mem_sup.mp (ha hx)
  exact mem_sup.mpr ⟨z, subset_span hz, y, hp hy, rfl⟩

end Submodule
