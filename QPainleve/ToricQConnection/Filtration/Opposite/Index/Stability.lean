/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Index.Maximum
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Index

/-! # Index stability by comparison inside invariant submodules -/

public section

open LinearMap Module Function Submodule Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hex : ∀ i, ⨆ j, P i j = ⊤)
    (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite K ((P i 0).Subquotient (P i 1)))
    {u : N} {x : Dual ℤ N} (hu : x u = 0)
    (hx : ∀ i, v i ≠ u → v i ≠ -u → x (v i) ≠ 0)
    {m : Dual ℤ N} (hm : m u = 1)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => (F u 0 ⊓ F (-u) 0)
local notation "A" => (fun i ↦ P i 0)
local notation "I" => {i : ι // ¬ (v i = u ∨ v i = -u)}
local notation "Q" => (fun i : I ↦ P (Subtype.val i) 0)

variable [Finite ι] (hv : Injective v) {b : ι → ℤ}
    (hk : Module.Finite K (intersectionStep P b))

include ha he hex hp hf hu hx hm hv hk

/-- It suffices to test the remaining diagonal on the vertical intersections
in a family of invariant submodules. The family must contain an enlargement
with the same nonvertical principal parts for every potential destabilizer.
If that enlargement can be the whole module, adjacent covering and ambient
index at most one exclude this case. A zero intersection needs no test. -/
theorem isIndexStable_iff_diagonalIndex_inf_opposite_nonpos
    (C : Set (Submodule K M))
    (hcover : ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (a l).invtSubmodule) →
      0 < diagonalIndex A S → ∃ D ∈ C, S ≤ D ∧ (∀ l, D ∈ (a l).invtSubmodule) ∧
        ∀ i, v i ≠ u → v i ≠ -u → S.map (P i 0).mkQ = D.map (P i 0).mkQ)
    (htop : ⊤ ∈ C → F u 1 ⊔ F (-u) 0 = ⊤ ∧ diagonalIndex A ⊤ ≤ 1) :
    IsIndexStable (fun l ↦ a l) A ↔
      ∀ D ∈ C, D ≠ ⊤ → (∀ l, D ∈ (a l).invtSubmodule) → (H) ⊓ D ≠ ⊥ →
        diagonalIndex Q ((H) ⊓ D) ≤ 0 := by
  constructor
  · intro h D _ hD hd _
    obtain ⟨S, hS, heq⟩ :=
      (isGreatest_diagonalIndex_and_isLeast_matchingIntersections
        ha he hex hp hf hu hx hd hm hv hk).1.1
    rw [← heq]
    exact h.nonpos (fun e ↦ hD (top_unique (e ▸ hS.1))) hS.2.1
  · intro h
    have hh := isIndexStable_iff_of_rayEquivariant he ha hex hf hv hp hk 0
    refine hh.mpr fun S hb ht hs ↦ le_of_not_gt fun hpos ↦ ?_
    change 0 < diagonalIndex A S at hpos
    obtain ⟨D, hC, hle, hd, hr⟩ := hcover S hb ht hs hpos
    obtain ⟨hmax, -, hstrict⟩ :=
      isGreatest_diagonalIndex_and_isLeast_matchingIntersections ha he hex hp hf hu hx hd hm hv hk
    by_cases hD : D = ⊤
    · subst D
      obtain ⟨hc, hi⟩ := htop hC
      have hlt := hstrict (by simpa using hc) S ⟨hle, hs, hr⟩ ht
      exact (hlt.trans_le hi).not_ge (Int.add_one_le_of_lt hpos)
    · have hpos' := hpos.trans_le (hmax.2 ⟨S, ⟨hle, hs, hr⟩, rfl⟩)
      exact (h D hC hD hd (by intro e; rw [e, diagonalIndex_bot] at hpos'; omega)).not_gt hpos'

end QPainleve.IntegralTorus
