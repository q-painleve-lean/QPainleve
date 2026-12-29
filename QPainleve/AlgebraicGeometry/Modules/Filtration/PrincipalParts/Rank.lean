/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.PrincipalParts.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Rank
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup

/-! # Flatness and pullback of a filtration with bundle grades -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {M : Y.Modules} {U : ℤ → Subobject M} {r : ℤ → ℕ}
    (ha : Antitone U) (he : ⨆ n, U n = ⊤)

section

include ha he

/-- Bundle grades strictly below a cut make the corresponding principal parts flat. -/
theorem isFlatOver_cokernel_of_grade_rank (c : ℤ)
    (hg : ∀ i, i < c → isVectorBundleOfRank Y (r i)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) :
    IsFlatOver (cokernel (U c).arrow) (𝟙 Y) :=
  isFlatOver_cokernel_of_int_grades ha he c fun i hi ↦
    isFlatOver_of_isFiniteLocallyFree (𝟙 Y) (isVectorBundleOfRank_iff.mp (hg i hi)).choose

omit he in
/-- The rank of one grade survives any pullback if the principal parts at
its lower endpoint are flat. -/
theorem grade_rank_pulled (g : T ⟶ Y) (n : ℤ) {k : ℕ}
    (hf : IsFlatOver (cokernel (U n).arrow) (𝟙 Y))
    (hg : isVectorBundleOfRank Y k
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl n)))))) :
    isVectorBundleOfRank T k (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  isVectorBundleOfRank_pulledCokernel g (ha (Int.le_add_one (le_refl n)))
    (mono_pullback_of_isFlatOver_quotient hf g) hg

/-- With flat grades strictly below `n`, only the rank at `n` is needed
to compute the rank of the pulled grade. -/
theorem grade_rank_pulled_of_flat_grades (g : T ⟶ Y) (n : ℤ) {k : ℕ}
    (hf : ∀ i, i < n → IsFlatOver
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i))))) (𝟙 Y))
    (hg : isVectorBundleOfRank Y k
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl n)))))) :
    isVectorBundleOfRank T k (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  grade_rank_pulled ha g n (isFlatOver_cokernel_of_int_grades ha he n hf) hg

/-- Bundle grades through `n` ensure that the rank at `n` survives every pullback. -/
theorem grade_rank_pulled_of_grade_rank (g : T ⟶ Y) (n : ℤ)
    (hg : ∀ i, i ≤ n → isVectorBundleOfRank Y (r i)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i)))))) :
    isVectorBundleOfRank T (r n) (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  grade_rank_pulled ha g n
    (isFlatOver_cokernel_of_grade_rank (r := r) ha he n (fun i hi ↦ hg i hi.le)) (hg n le_rfl)

end

/-- Pullback by images preserves antitonicity, the grade ranks and exhaustiveness. -/
theorem pulled_filtration_of_grade_rank {I : Type*} {P : I → ℤ → Subobject M} {d : I → ℕ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    (he : ∀ i, ⨆ n, P i n = ⊤) (g : T ⟶ Y) :
    (∀ i, Antitone (fun n ↦ pulled g (P i n))) ∧
    (∀ i n, isVectorBundleOfRank T (d i)
      (cokernel (ofLE _ _ (pulled_mono g (ha i (Int.le_add_one (le_refl n))))))) ∧
    ∀ i, ⨆ n, pulled g (P i n) = ⊤ :=
  ⟨fun i ↦ (pulled_mono g).comp_antitone (ha i),
    fun i n ↦ grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) g n
      (fun j _ ↦ hg i j),
    fun i ↦ by rw [← pulled_iSup, he, pulled_top]⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
