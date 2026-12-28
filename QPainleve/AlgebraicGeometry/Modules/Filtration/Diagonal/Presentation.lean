/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Transition
import QPainleve.Algebra.BigOperators.Finset.Int
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # Independence of the auxiliary cut in finite interval presentations -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

local notation "cut" c:arg => fun i ↦ P i (c i)
local notation "inc" a:arg b:arg p:arg =>
  ((fun i ↦ ha i (p i)) : (cut b) ≤ (cut a))

include ha hg

/-- A single threshold works for every requested cut c. At each auxiliary
lower bound l below the threshold and c, the interval computation is a map
of bundles of the predicted rank difference. Enlarging the computation to
any lower l' gives a bicartesian square even after arbitrary base change.

Thus the induced maps on kernels and cokernels of the pulled differentials
are isomorphisms. No flatness of either of these two cohomology objects
and no exhaustiveness of the filtrations is assumed. -/
theorem HasDiagonalIndex.exists_interval (h : HasDiagonalIndex P d e) :
    ∃ n : ℕ, ∀ (c l : I → ℤ) (hl : l ≤ c), l ≤ (fun _ ↦ -(n : ℤ)) → ∃ r s : ℕ,
      HasDiagonalRank (cut l) r ∧
      isVectorBundleOfRank Y s (∏ᶜ fun i ↦ cokernel (ofLE _ _ (ha i (hl i)))) ∧
      (r : ℤ) - s = e - ∑ i, c i * (d i : ℤ) ∧
      ∀ (l' : I → ℤ) (hl' : l' ≤ l) {T : Scheme.{u}} (g : T ⟶ Y),
        BicartesianSq ((Modules.pullback g).map (ofLE _ _ (iInf_mono (inc l' l hl'))))
          ((Modules.pullback g).map (intervalRestriction (inc l c hl)))
          ((Modules.pullback g).map (intervalRestriction (inc l' c (le_trans hl' hl))))
          ((Modules.pullback g).map (intervalProductMap (inc l c hl) (inc l' c (le_trans hl' hl))
            le_rfl (inc l' l hl'))) := by
  obtain ⟨n, hn⟩ := h.exists_lower ha hg
  refine ⟨n, fun c l hl hlow ↦ ?_⟩
  obtain ⟨r, hr, er⟩ := hn l hlow
  refine ⟨r, _, hr, interval_product_rank ha hl (d := d) (fun i j _ ↦ hg i j), ?_, ?_⟩
  · rw [er, ← Finset.interval_index d hl, add_sub_cancel_right]
  · intro l' hl' T g
    have := hr.epi
    exact bicartesianSq_map_intervalRestriction g (inc l c hl) (inc l' l hl') fun i ↦
      isFlatOver_of_isFiniteLocallyFree (𝟙 Y) (isVectorBundleOfRank_iff.mp
        (interval_rank (ha i) (d i) (fun j _ ↦ hg i j) (hl' i))).choose

end AlgebraicGeometry.Scheme.Modules.Filtration
