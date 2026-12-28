/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
import QPainleve.AlgebraicGeometry.Modules.Flat.Descent
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup
import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient

/-! # Ambient flatness from a global or local diagonal index -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, n < 0 → IsFlatOver
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))) (𝟙 Y))

include ha he hg

/-- A witness to the index yields flatness of the ambient sheaf, even
over a further base over which the original scheme is flat. -/
theorem HasDiagonalIndex.isFlatOver (h : HasDiagonalIndex P d e) (π : Y ⟶ T) [Flat π] :
    M.IsFlatOver π := by
  obtain ⟨n, _, hr, _⟩ := hasDiagonalIndex_iff.mp h
  exact hr.isFlatOver (fun i ↦ isFlatOver_cokernel_of_int_grades (ha i) (he i) _
    (fun k hk ↦ hg i k (hk.trans_le (neg_nonpos.mpr (Int.natCast_nonneg n))))) π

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
        (fun i n hn ↦ IsFlatOver.of_iso
          (pulledCokernelIso f (ha i (Int.le_add_one (le_refl n))) (by infer_instance))
          ((hg i n hn).pullback_id f)) _
  have := isFlatOver_id_iff.mp hf
  exact IsFlatOver.of_flat π

end AlgebraicGeometry.Scheme.Modules.Filtration
