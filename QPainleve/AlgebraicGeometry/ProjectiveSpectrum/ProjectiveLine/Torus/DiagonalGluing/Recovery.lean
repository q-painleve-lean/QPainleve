/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing.Basic

/-!
# Recovering the visible rows of a family of diagonal lattices

At a fixed end, vary the other bounds and keep one index fixed.
This recovers the corresponding filtration step, provided the other
rows exhaust the module. A zero weight is invisible at both ends.
-/

public section

open LaurentPolynomial Submodule

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices.IsDiagonal

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    {L : (ι → ℤ) → PolynomialLattices R M} (hL : IsDiagonal L P b)

include hL

/-- At each end only the rows of the corresponding strict sign occur. -/
theorem mem_chart_iff (c : ι → ℤ) (j : Fin 2) (s : M) :
    s ∈ (L c).chart j ↔ ∀ i, (if j = 0 then 0 < b i else b i < 0) → s ∈ P i (c i) := by
  rw [← SetLike.mem_coe (p := (L c).chart j), hL]
  split <;> rfl

/-- Recover one step by imposing all the bounds at its end, allowing
the other bounds to vary freely. -/
theorem mem_step_iff_exists_mem_chart {i : ι} {j : Fin 2}
    (hi : if j = 0 then 0 < b i else b i < 0) (n : ℤ) (s : M)
    (hex : ∀ k, k ≠ i → (if j = 0 then 0 < b k else b k < 0) → ∃ m, s ∈ P k m) :
    s ∈ P i n ↔ ∃ c : ι → ℤ, c i = n ∧ s ∈ (L c).chart j := by
  classical
  constructor
  · intro hs
    choose! c hc using hex
    refine ⟨Function.update c i n, Function.update_self .., (hL.mem_chart_iff _ _ _).mpr ?_⟩
    intro k hk
    by_cases h : k = i
    · subst k
      rwa [Function.update_self]
    rw [Function.update_of_ne h]
    exact hc k h hk
  · rintro ⟨c, rfl, hs⟩
    exact (hL.mem_chart_iff c j s).mp hs i hi

variable {S N : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    [Module S[T;T⁻¹] N] {Q : ι → ℤ → Submodule S N}
    {K : (ι → ℤ) → PolynomialLattices S N} (hK : IsDiagonal K Q b)

include hK in
/-- Preserving both charts at every cut is equivalent to preserving each
visible filtration step. Exhaustion is needed only in the source. -/
theorem mapsTo_chart_iff (hex : ∀ i, b i ≠ 0 → ∀ s, ∃ n, s ∈ P i n) (f : M → N) :
    (∀ c j, Set.MapsTo f ((L c).chart j) ((K c).chart j)) ↔
      ∀ i, b i ≠ 0 → ∀ n, Set.MapsTo f (P i n) (Q i n) := by
  constructor
  · intro h i hi n s hs
    let j : Fin 2 := if 0 < b i then 0 else 1
    have hj : if j = 0 then 0 < b i else b i < 0 := by
      unfold j
      split
      · rwa [ite_eq_left rfl]
      · rw [ite_eq_right one_ne_zero]
        omega
    obtain ⟨c, rfl, hc⟩ := (hL.mem_step_iff_exists_mem_chart hj n s
      (fun k _ hk ↦ hex k (by split at hk <;> omega) s)).mp hs
    exact (hK.mem_chart_iff c j _).mp (h c j hc) i hj
  · intro h c j s hs
    exact (hK.mem_chart_iff c j _).mpr fun i hi ↦
      h i (by split at hi <;> omega) (c i) ((hL.mem_chart_iff c j s).mp hs i hi)

/-- A diagonal family determines all the visible rows. No exhaustion or
monotonicity is required for the competing presentation. -/
theorem eq_iff {Q : ι → ℤ → Submodule R M} {K : (ι → ℤ) → PolynomialLattices R M}
    (hK : IsDiagonal K Q b) (hex : ∀ i, b i ≠ 0 → ∀ s, ∃ n, s ∈ P i n) :
    L = K ↔ ∀ i, b i ≠ 0 → P i = Q i := by
  constructor
  · rintro rfl
    have h := (hL.mapsTo_chart_iff hK hex id).mp fun _ _ ↦ Set.mapsTo_id _
    have hex' (i) (hi : b i ≠ 0) (s : M) : ∃ n, s ∈ Q i n := by
      obtain ⟨n, hn⟩ := hex i hi s
      exact ⟨n, h i hi n hn⟩
    have h' := (hK.mapsTo_chart_iff hL hex' id).mp fun _ _ ↦ Set.mapsTo_id _
    exact fun i hi ↦ funext fun n ↦ le_antisymm (fun _ hx ↦ h i hi n hx) (fun _ hx ↦ h' i hi n hx)
  · intro h
    funext c
    refine PolynomialLattices.ext fun j ↦ SetLike.ext fun s ↦ ?_
    rw [hL.mem_chart_iff, hK.mem_chart_iff]
    refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
    rw [h i (by split at hi <;> omega)]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices.IsDiagonal
