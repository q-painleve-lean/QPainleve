/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Flat
public import QPainleve.AlgebraicGeometry.Modules.Filtration.PrincipalParts
import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient

/-! # Flatness and arbitrary base change from a diagonal index -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

section

variable {U : ℤ → Subobject M} {r : ℤ → ℕ} (ha : Antitone U) (he : ⨆ n, U n = ⊤)
    (hg : ∀ n, isVectorBundleOfRank Y (r n)
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl n))))))

include ha he hg

/-- Bundle grades make every principal part flat over the base. -/
theorem isFlatOver_cokernel_of_grade_rank (c : ℤ) :
    IsFlatOver (cokernel (U c).arrow) (𝟙 Y) :=
  isFlatOver_cokernel_of_intervals ha he c fun _ h ↦
    isFlatOver_of_isFiniteLocallyFree (𝟙 Y)
      (isVectorBundleOfRank_iff.mp (interval_rank_eq_sum ha r (fun i _ ↦ hg i) h)).choose

/-- The same grade rank is valid after an arbitrary pullback, using only
exhaustion on the original scheme. -/
theorem grade_rank_pulled (g : T ⟶ Y) (n : ℤ) :
    isVectorBundleOfRank T (r n) (cokernel (ofLE _ _
      (pulled_mono g (ha (Int.le_add_one (le_refl n)))))) :=
  (isVectorBundleOfRank T (r n)).prop_of_iso
    (pulledCokernelIso g (ha (Int.le_add_one (le_refl n)))
      (mono_pullback_of_isFlatOver_quotient
        (isFlatOver_cokernel_of_grade_rank ha he hg n) g))
    (isVectorBundleOfRank_pullback g (hg n))

end

variable [Fintype I] (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha he hg

/-- A witness to the index yields flatness of the ambient sheaf, even
over a further base over which the original scheme is flat. -/
theorem HasDiagonalIndex.isFlatOver (h : HasDiagonalIndex P d e) (π : Y ⟶ T) [Flat π] :
    M.IsFlatOver π := by
  obtain ⟨n, hn⟩ := h.eventually_uniform ha hg
  refine isFlatOver_of_coinitial_isFiniteLocallyFree (c := fun m : ℕ ↦
    fun _ ↦ -((n + m : ℕ) : ℤ)) ha he (fun _ _ hij _ ↦
      neg_le_neg (Int.ofNat_le.mpr (Nat.add_le_add_left hij n)))
      (fun i l ↦ ⟨(-l).toNat, by omega⟩) π ?_
  intro m
  obtain ⟨_, hr, -⟩ := hn (n + m) (Nat.le_add_right ..)
  exact (isVectorBundleOfRank_iff.mp hr.rank).choose

/-- A common index bound survives every base change. Only its epicity
and flatness of principal parts are used to preserve the intersection. -/
theorem HasDiagonalIndex.baseChange (h : HasDiagonalIndex P d e) (g : T ⟶ Y) :
    HasDiagonalIndex (fun i n ↦ pulled g (P i n)) d e := by
  obtain ⟨n, r, hr, hnr⟩ := hasDiagonalIndex_iff.mp h
  have := hr.epi
  exact hasDiagonalIndex_iff.mpr ⟨n, r, hr.baseChange g
    (mono_pullback_iInf_of_epi _ (fun i ↦
      isFlatOver_cokernel_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) (hg i) _) g), hnr⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
