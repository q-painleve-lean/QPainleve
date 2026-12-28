/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.Modules.Filtration.PrincipalParts.Rank

/-! # Arbitrary base change at a witnessing cut -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

/-- Flat grades strictly below a cut preserve its kernel rank under base change,
without any rank assumption on the grades. -/
theorem HasDiagonalRank.baseChange_of_flat_grades [Finite I] {c : I → ℤ} {r : ℕ}
    (h : HasDiagonalRank (fun i ↦ P i (c i)) r) (g : T ⟶ Y)
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hf : ∀ i n, n < c i → IsFlatOver
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))) (𝟙 Y)) :
    HasDiagonalRank (fun i ↦ pulled g (P i (c i))) r :=
  h.baseChange_of_isFlatOver g fun i ↦
    Filtration.isFlatOver_cokernel_of_int_grades (ha i) (he i) (c i) (hf i)

/-- A chosen cut retains its kernel rank under arbitrary pullback.
Only the grades below each component of the cut enter the flatness test. -/
theorem HasDiagonalRank.baseChange_of_grade_rank [Finite I] {c : I → ℤ} {r : ℕ}
    {ranks : I → ℤ → ℕ}
    (h : HasDiagonalRank (fun i ↦ P i (c i)) r) (g : T ⟶ Y)
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, n < c i → isVectorBundleOfRank Y (ranks i n)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n)))))) :
    HasDiagonalRank (fun i ↦ pulled g (P i (c i))) r :=
  h.baseChange_of_flat_grades g ha he fun i n hn ↦
    isFlatOver_of_isFiniteLocallyFree (𝟙 Y) (isVectorBundleOfRank_iff.mp (hg i n hn)).choose

namespace Filtration

variable [Fintype I]

/-- An epic witness with flat principal parts proves the index after arbitrary base change. -/
theorem hasDiagonalIndex_baseChange_of_isFlatOver {n r : ℕ}
    (hr : HasDiagonalRank (fun i ↦ P i (-(n : ℤ))) r)
    (hnr : (r : ℤ) = e + n * ∑ i, (d i : ℤ))
    (hf : ∀ i, IsFlatOver (cokernel (P i (-(n : ℤ))).arrow) (𝟙 Y)) (g : T ⟶ Y) :
    HasDiagonalIndex (fun i k ↦ pulled g (P i k)) d e :=
  hasDiagonalIndex_iff.mpr ⟨n, r, hr.baseChange_of_isFlatOver g hf, hnr⟩

variable (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha he hg

/-- A common index bound survives every base change. Only its epicity
and flatness of principal parts are used to preserve the intersection. -/
theorem HasDiagonalIndex.baseChange (h : HasDiagonalIndex P d e) (g : T ⟶ Y) :
    HasDiagonalIndex (fun i n ↦ pulled g (P i n)) d e := by
  obtain ⟨n, r, hr, hnr⟩ := hasDiagonalIndex_iff.mp h
  exact hasDiagonalIndex_iff.mpr ⟨n, r,
    hr.baseChange_of_grade_rank (ranks := fun i _ ↦ d i) g ha he (fun i j _ ↦ hg i j), hnr⟩

end Filtration

end AlgebraicGeometry.Scheme.Modules
