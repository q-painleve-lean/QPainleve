/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Window.Locus

/-! # Detecting the full integer window condition

Every individual cut defines an open. For all cuts simultaneously we use
the set-theoretic intersection, so no finite test set is required.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (h : HasLocalDiagonalIndex P d e) (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    (he : ∀ i, ⨆ n, P i n = ⊤)

local notation "D" => fun i ↦ (d i : ℤ)
local notation "χ" c:arg => e - c ⬝ᵥ D

include he

/-- A test family satisfies all the window conditions precisely when its
image lies in the intersection of the individual window opens. -/
theorem allWindows_pulled_iff {T : Scheme.{u}} (g : T ⟶ Y) :
    AllWindows e D (fun i n ↦ pulled g (P i n)) ↔
      Set.range g ⊆ ⋂ c : I → ℤ, (h.windowLocus ha hg c : Set Y) := by
  rw [allWindows_iff, Set.subset_iInter_iff]
  exact forall_congr' fun c ↦ h.window_pulled_iff ha hg he c g

include ha hg

include h in
/-- For filtrations of locally fixed index, all nonzero windows are detected
by the ranks of the recomputed intersections at geometric points. The rank
at a balanced cut is left unrestricted. -/
theorem allWindows_iff_forall_geometric_rank :
    AllWindows e D P ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y)
        (c : I → ℤ), χ c ≠ 0 →
          isVectorBundleOfRank (Spec (.of K)) (χ c).toNat
            (⨅ i, pulled x (P i (c i)) : Subobject _) := by
  rw [allWindows_iff]
  constructor
  · intro hw K _ _ x c hc
    exact (h.window_iff_forall_geometric_rank ha hg he c hc).mp (hw c) x
  · intro hr c
    by_cases hc : χ c = 0
    · rw [hc]
      exact window_zero _
    exact (h.window_iff_forall_geometric_rank ha hg he c hc).mpr fun x ↦ hr x c hc

include h in
/-- Equivalently, on every test scheme both the intersection and the
obstruction have the expected ranks away from index zero. -/
theorem allWindows_iff_forall_pulled_ranks :
    AllWindows e D P ↔
      ∀ {T : Scheme.{u}} (g : T ⟶ Y) (c : I → ℤ), χ c ≠ 0 →
        isVectorBundleOfRank T (χ c).toNat (⨅ i, pulled g (P i (c i)) : Subobject _) ∧
          isVectorBundleOfRank T (-(χ c)).toNat
            (cokernel (quotientDiagonal (fun i ↦ pulled g (P i (c i))))) := by
  constructor
  · intro hw T g c hc
    exact h.ranks_pulled_of_window ha hg he c hc (allWindows_iff.mp hw c) g
  · intro hr
    exact (h.allWindows_iff_forall_geometric_rank ha hg he).mpr fun x c hc ↦ (hr x c hc).1

/-- In particular the zero cut of an index-one family gives an invertible
sheaf and an epic diagonal after every change of base. -/
theorem line_pulled_of_window (h₁ : HasLocalDiagonalIndex P d 1)
    (hw : Window 1 (fun i ↦ P i 0))
    {T : Scheme.{u}} (g : T ⟶ Y) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T
      (⨅ i, pulled g (P i 0) : Subobject _) ∧
      Epi (quotientDiagonal (fun i ↦ pulled g (P i 0))) := by
  have hr := h₁.ranks_pulled_of_window ha hg he 0 (by simp) (by simpa using hw) g
  simpa [isVectorBundleOfRank_one, Preadditive.epi_iff_isZero_cokernel] using hr

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
