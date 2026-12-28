/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
import QPainleve.AlgebraicGeometry.Modules.Flat.Descent
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup

/-! # Ambient flatness from a global or local diagonal index -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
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

/-- A local index forces flatness of the ambient sheaf, with no global
bound or quasi-coherence assumption on that sheaf. -/
theorem HasLocalDiagonalIndex.isFlatOver (h : HasLocalDiagonalIndex P d e)
    (π : Y ⟶ T) [Flat π] : M.IsFlatOver π := by
  have hf : M.IsFlatOver (𝟙 Y) := by
    refine (isFlatOver_id_iff_of_mem_fpqcTopology M Y.affineCover.f
      (Scheme.zariskiTopology_le_fpqcTopology _ Y.affineCover.mem_grothendieckTopology)).mpr
      fun j ↦ ?_
    cases isEmpty_or_nonempty (Y.affineCover.X j) with
    | inl h₀ => exact isFlatOver_id_iff.mpr fun x ↦ isEmptyElim x
    | inr h₁ =>
      let f := Y.affineCover.f j
      exact (hasLocalDiagonalIndex_iff.mp h f).isFlatOver
        (fun i ↦ (pulled_mono f).comp_antitone (ha i))
        (fun i ↦ by simp only [Function.comp_apply, ← pulled_iSup, he, pulled_top])
        (fun i n ↦
          grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) f n (fun k _ ↦ hg i k)) _
  have := isFlatOver_id_iff.mp hf
  exact IsFlatOver.of_flat π

end AlgebraicGeometry.Scheme.Modules.Filtration
