/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Index.Basic
import QPainleve.Algebra.QuantumTorus.Ray.Matching
import QPainleve.ToricQConnection.Filtration.Opposite.Jets
import TauCeti.Logic.Function.Extend

/-! # The least maximizer at fixed nonvertical principal parts

Inside an invariant submodule, keep its nonvertical principal parts
and generate from its central intersection by all character shifts.
This gives a least maximizer even before passage to a rational space.
-/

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
    {D : Submodule K M} (hd : ∀ l, D ∈ (a l).invtSubmodule)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => (F u 0 ⊓ F (-u) 0) ⊓ D
local notation "A" => (fun i ↦ P i 0)
local notation "I" => {i : ι // ¬ (v i = u ∨ v i = -u)}
local notation "Q" => (fun i : I ↦ P (Subtype.val i) 0)

local notation "J" => ⨆ j : ℤ, (F u j ⊓ F (-u) (-j)) ⊓ D
variable {m : Dual ℤ N} (hm : m u = 1)

include ha he hex hp hf hu hx hd hm

variable [Finite ι] (hv : Injective v) {b : ι → ℤ}
    (hk : Module.Finite K (intersectionStep P b))

include hv hk

/-- The remaining index is the maximum over invariant submodules with
the given nonvertical principal parts. The generated submodule is the
least maximizer. Under adjacent covering every proper member loses index. -/
theorem isGreatest_diagonalIndex_and_isLeast_iSup_inf_opposite :
    let U := {S : Submodule K M | S ≤ D ∧ (∀ l, S ∈ (a l).invtSubmodule) ∧
      ∀ i, v i ≠ u → v i ≠ -u → S.map (P i 0).mkQ = D.map (P i 0).mkQ}
    IsGreatest (diagonalIndex A '' U) (diagonalIndex Q (H)) ∧
      IsLeast {S ∈ U | diagonalIndex A S = diagonalIndex Q (H)} (J) ∧
      ((F u 1 ⊓ D) ⊔ (F (-u) 0 ⊓ D) = D →
        ∀ S ∈ U, S ≠ D → diagonalIndex A S < diagonalIndex A D) := by
  intro U
  have hne : u ≠ -u := by
    intro e
    have h := congrArg m e
    rw [map_neg, hm] at h
    omega
  have h (S) (hs : S ∈ U) :=
    (finite_and_diagonalIndex_eq_sub_sub_of_opposite ha he hex hp hf hu hx
      (fun _ _ _ ↦ hd _) hv hk hne hs.2.1 (inf_le_left.trans hs.1) hs.2.2).2.2.2.2
  have hrow (w : N) : Antitone (F w) ∧ (⨆ i, F w i) = ⊤ :=
    Function.extend_mem v (u := P) (v := fun _ ↦ ⊤)
      (S := fun _ ↦ {p | Antitone p ∧ (⨆ i, p i) = ⊤}) (fun i ↦ ⟨ha i, hex i⟩)
      (fun _ ↦ ⟨fun _ _ _ ↦ le_rfl, by simp⟩) w
  have hmin := isLeast_iSup_inf_opposite_with_sup_eq (isRayEquivariant_extend he u)
    (isRayEquivariant_extend he (-u)) hd hm (hrow _).1 (hrow _).1
  rw [matchingIntersections_def] at hmin
  obtain ⟨hji, hle, hcent, hsum⟩ := hmin.1
  have hJ : (J) ∈ U := by
    refine ⟨hle, hji, fun i hi hi' ↦ ?_⟩
    exact (map_mkQ_eq_of_inf_opposite_le he (fun j _ ↦ ⟨ha j, hex j, hp j, hf j⟩)
      (he i) (ha i) hu (hx i hi hi') (hd _) (by rw [hex]; exact le_top) 0 0 0
      hcent hle).symm
  have hgen := isGreatest_matchingIntersections (isRayEquivariant_extend he u)
    (isRayEquivariant_extend he (-u)) hd hm (hrow _).1 (hrow _).1
    (by rw [(hrow _).2]; exact le_top) (by rw [(hrow _).2]; exact le_top)
  rw [matchingIntersections_def] at hgen
  have hj := (h _ hJ).2.mpr ⟨hcent, by rwa [inf_comm (J), inf_comm (J)]⟩
  have hm' : IsLeast {S ∈ U | diagonalIndex A S = diagonalIndex Q (H)} (J) := by
    refine ⟨⟨hJ, hj⟩, ?_⟩
    rintro S ⟨hS, heq⟩
    obtain ⟨hH, hcov⟩ := (h S hS).2.mp heq
    exact hmin.2 ⟨hS.2.1, hS.1, hH, by rwa [inf_comm _ S, inf_comm _ S]⟩
  have hb (S) (hS : S ∈ U) : diagonalIndex A S ≤ diagonalIndex Q (H) := by
    rw [(h S hS).1]
    omega
  refine ⟨⟨⟨_, hJ, hj⟩, ?_⟩, hm', ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact hb S hS
  · intro hc S hS hne
    have htop : D ≤ (J) := hgen.2 ⟨le_rfl, hd, hc⟩
    rw [← le_antisymm hle htop, hj]
    exact lt_of_le_of_ne (hb S hS) fun e ↦
      hne (le_antisymm hS.1 (htop.trans (hm'.2 ⟨hS, e⟩)))

end QPainleve.IntegralTorus
