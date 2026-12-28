/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.PrincipalParts.Basic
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

omit he in
/-- The rank of one grade survives any pullback if the principal parts at
its lower endpoint are flat. -/
theorem grade_rank_pulled (g : T ⟶ Y) (n : ℤ) {k : ℕ}
    (hf : IsFlatOver (cokernel (U n).arrow) (𝟙 Y))
    (hg : isVectorBundleOfRank Y k
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl n)))))) :
    isVectorBundleOfRank T k (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  (isVectorBundleOfRank T k).prop_of_iso
    (pulledCokernelIso g (ha (Int.le_add_one (le_refl n)))
      (mono_pullback_of_isFlatOver_quotient hf g))
    (isVectorBundleOfRank_pullback g hg)

/-- Bundle grades through `n` ensure that the rank at `n` survives every pullback. -/
theorem grade_rank_pulled_of_grade_rank (g : T ⟶ Y) (n : ℤ)
    (hg : ∀ i, i ≤ n → isVectorBundleOfRank Y (r i)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) :
    isVectorBundleOfRank T (r n) (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  grade_rank_pulled ha g n
    (isFlatOver_cokernel_of_grade_rank (r := r) ha he n (fun i hi ↦ hg i hi.le)) (hg n le_rfl)

end AlgebraicGeometry.Scheme.Modules.Filtration
