/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Stratum
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Window.Locus
import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # The minimal obstruction stratum and the window open -/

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
    (he : ∀ i, ⨆ n, P i n = ⊤) (c : I → ℤ)

local notation "χ" => e - ∑ i, c i * (d i : ℤ)

include he

/-- For nonzero index, the minimal stratum is precisely the window open
as a subobject of the base. This identifies the scheme structure as well. -/
theorem obstructionStratum_eq_windowLocus (hc : χ ≠ 0) :
    h.obstructionStratum ha hg c (-χ).toNat = Subobject.mk (h.windowLocus ha hg c).ι := by
  have aux {T : Scheme.{u}} (g : T ⟶ Y) :
      (h.obstructionStratum ha hg c (-χ).toNat).Factors g ↔
        (Subobject.mk (h.windowLocus ha hg c).ι).Factors g := by
    obtain ⟨ha', hg', he'⟩ := pulled_filtration_of_grade_rank ha hg he g
    rw [obstructionStratum_factors_iff,
      ← (h.baseChange g).window_iff_isVectorBundleOfRank_cokernel
        ha' hg' he' c hc,
      h.window_pulled_iff ha hg he c g, IsOpenImmersion.mk_factors_iff, Scheme.Opens.range_ι]
  exact le_antisymm (le_of_factors ((aux _).mp (factors_self _)))
    (le_of_factors ((aux _).mpr (factors_self _)))

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
