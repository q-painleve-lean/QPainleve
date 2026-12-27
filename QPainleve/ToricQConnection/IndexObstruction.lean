/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.RootPowers

/-!
# Index obstruction to a proper submodule

In the periodic case of §3.3, a simple submodule determines a charge relation with
period a power of the shift. At intermediate rank the norm of the relation
is at least four, contradicting the upper bound two from the endomorphism
index. The local input for a minimal stable subspace consists of its
multiplicities, rank, determinant period and index bound.
-/

public section

open TauCeti.SplitTorus Multiplicative Module

namespace QPainleve.ToricQConnection

open Toric

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]
  {b : Basis (Fin 2) ℤ N} {v : ι → N} {R : Type*} [CommRing R] [Nontrivial R]
  {t : ι → Rˣ} {q : Rˣ}

local notation "A" => Fintype.linearCombination ℤ v

/-- The numerical simplicity criterion of §3.3. It suffices to realize the
local rank, period and index data for minimal nonzero proper stable subspaces.
The rank functional on multiplicities can be any integral linear functional. -/
theorem eq_bot_or_eq_top_of_index_bound {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (F : V → V)
    (hv : ∀ i, ¬ ∃ w, 2 • w = v i) (hQ : ∀ y, 0 ≤ relationNorm b v y)
    (d : (A).ker) (hd : (relationNorm b v).radical ≤ ℤ ∙ d)
    (hG : AvoidsRootPowers b v t q) (r : (A).ker →ₗ[ℤ] ℤ) (hr : r d = finrank K V)
    (hlocal : ∀ W : Submodule K V, W ≠ ⊤ →
      Minimal (fun U : Submodule K V ↦ U ≠ ⊥ ∧ Set.MapsTo F U U) W →
      ∃ (x : (A).ker) (n : ℤ), r x = finrank K W ∧
        periodMap v t (ofAdd x) = q ^ n ∧ relationNorm b v x ≤ 2)
    (W : Submodule K V) (hW : Set.MapsTo F W W) : W = ⊥ ∨ W = ⊤ := by
  by_contra! h
  obtain ⟨U, ⟨hne, hU, hle⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun U : Submodule K V ↦ U ≠ ⊥ ∧ Set.MapsTo F U U ∧ U ≤ W)
    ⟨W, h.1, hW, le_rfl⟩
  have hlt : U ≠ ⊤ := ne_top_of_le_ne_top h.2 hle
  obtain ⟨x, n, hdim, hp, hi⟩ := hlocal U hlt
    ⟨⟨hne, hU⟩, fun _ hs hsU ↦ hmin ⟨hs.1, hs.2, hsU.trans hle⟩ hsU⟩
  have hx : x ∉ (relationNorm b v).radical := by
    suffices hn : x ∉ ℤ ∙ d from fun hx ↦ hn (hd hx)
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, rfl⟩
    rw [map_smul, hr, smul_eq_mul] at hdim
    have hl := Submodule.finrank_lt hlt
    have hu : 0 < finrank K U := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
    have hpos : (0 : ℤ) < finrank K V := by omega
    have ha : 0 < a := (Int.mul_lt_mul_right hpos).mp (by rw [zero_mul, hdim]; omega)
    have hb : a < 1 := (Int.mul_lt_mul_right hpos).mp (by rw [one_mul, hdim]; omega)
    omega
  exact (by decide : ¬ (4 : ℤ) ≤ 2) ((hG.four_le_relationNorm hv hQ x hx hp).trans hi)

end QPainleve.ToricQConnection
