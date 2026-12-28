/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.PrincipalParts
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Interval
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient

/-! # Flatness and pullback of a filtration with bundle grades -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {M : Y.Modules} {U : ℤ → Subobject M} {r : ℤ → ℕ}
    (ha : Antitone U) (he : ⨆ n, U n = ⊤)

include ha he

/-- Bundle grades strictly below a cut make the corresponding principal parts flat. -/
theorem isFlatOver_cokernel_of_grade_rank (c : ℤ)
    (hg : ∀ i, i < c → isVectorBundleOfRank Y (r i)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) :
    IsFlatOver (cokernel (U c).arrow) (𝟙 Y) :=
  isFlatOver_cokernel_of_intervals ha he c fun _ h ↦
    isFlatOver_of_isFiniteLocallyFree (𝟙 Y)
      (isVectorBundleOfRank_iff.mp
        (interval_rank_eq_sum ha r (fun i hi ↦ hg i (Finset.mem_Ico.mp hi).2) h)).choose

/-- Grades up to and including `n` suffice to preserve the rank at `n`
under arbitrary pullback. -/
theorem grade_rank_pulled (g : T ⟶ Y) (n : ℤ)
    (hg : ∀ i, i ≤ n → isVectorBundleOfRank Y (r i)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) :
    isVectorBundleOfRank T (r n) (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  (isVectorBundleOfRank T (r n)).prop_of_iso
    (pulledCokernelIso g (ha (Int.le_add_one (le_refl n)))
      (mono_pullback_of_isFlatOver_quotient
        (isFlatOver_cokernel_of_grade_rank (r := r) ha he n (fun i hi ↦ hg i hi.le)) g))
    (isVectorBundleOfRank_pullback g (hg n le_rfl))

end AlgebraicGeometry.Scheme.Modules.Filtration
