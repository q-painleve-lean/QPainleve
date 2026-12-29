/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Field
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.VectorBundle.FittingIdeal

/-! # Open upper bounds on fibre dimension -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {Y T : Scheme.{u}}

namespace Modules

open TauCeti.AlgebraicGeometry

variable (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (k : ℕ)

/-- The open where the dimension of the fibre of `M` is at most `k`. -/
def fiberRankLELocus : Y.Opens :=
  (M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k).support.compl

/-- The Fitting ideal description of the upper bound on fibre dimension. -/
theorem fiberRankLELocus_def :
    M.fiberRankLELocus k = (M.fittingIdeal
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k).support.compl := by
  rfl

/-- The fibre rank bound commutes with arbitrary base change. -/
theorem fiberRankLELocus_eq_preimage (g : T ⟶ Y) {N : T.Modules}
    [N.IsQuasicoherent] [N.IsFiniteType] (e : (pullback g).obj M ≅ N) :
    N.fiberRankLELocus k = g ⁻¹ᵁ M.fiberRankLELocus k := by
  unfold fiberRankLELocus
  rw [← IdealSheafData.compl_support_comap, ← fittingIdeal_pullback]
  exact congrArg (fun I : T.IdealSheafData ↦ I.support.compl)
    (fittingIdeal_congr (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) e k).symm

@[simp] theorem fiberRankLELocus_pullback (g : T ⟶ Y) :
    ((pullback g).obj M).fiberRankLELocus k = g ⁻¹ᵁ M.fiberRankLELocus k :=
  M.fiberRankLELocus_eq_preimage k g (Iso.refl _)

/-- A field-valued point lands in the open exactly when its fibre has rank at most `k`. -/
theorem range_subset_fiberRankLELocus_iff {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) :
    Set.range x ⊆ M.fiberRankLELocus k ↔ ∃ r : ℕ,
      isVectorBundleOfRank (Spec (.of K)) r ((pullback x).obj M) ∧ r ≤ k := by
  unfold fiberRankLELocus
  rw [← Hom.preimage_eq_top_iff_range_subset, ← IdealSheafData.comap_eq_top_iff]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := exists_isVectorBundleOfRank_of_field ((pullback x).obj M)
    refine ⟨r, hr, ?_⟩
    obtain ⟨hf, hc⟩ := isVectorBundleOfRank_iff.mp hr
    rw [← (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hc default]
    exact (M.comap_fittingIdeal_eq_top_iff _ x hf).mp h _
  · rintro ⟨r, hr, hle⟩
    obtain ⟨hf, hc⟩ := isVectorBundleOfRank_iff.mp hr
    exact (M.comap_fittingIdeal_eq_top_iff _ x hf).mpr fun p ↦
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hc p).le.trans hle

/-- Membership in the rank open can be tested over the residue field. -/
theorem mem_fiberRankLELocus_iff (y : Y) :
    y ∈ M.fiberRankLELocus k ↔ ∃ r : ℕ,
      isVectorBundleOfRank (Spec (Y.residueField y)) r
        ((pullback (Y.fromSpecResidueField y)).obj M) ∧ r ≤ k := by
  have hmem := M.range_subset_fiberRankLELocus_iff k (Y.fromSpecResidueField y)
  erw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff] at hmem
  exact hmem

/-- Increasing the bound enlarges the fibre rank open. -/
theorem fiberRankLELocus_monotone : Monotone M.fiberRankLELocus := by
  intro i j hij
  exact (TopologicalSpace.Closeds.complOrderIso Y).monotone
    (IdealSheafData.support_antitone (M.fittingIdeal_monotone
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) hij))

/-- A global bound on local generators means the Fitting ideal is the unit ideal. -/
theorem fiberRankLELocus_eq_top_iff_fittingIdeal_eq_top (n : ℕ) :
    M.fiberRankLELocus n = ⊤ ↔
      M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n = ⊤ := by
  rw [fiberRankLELocus_def, ← IdealSheafData.support_eq_bot_iff]
  rw [← TopologicalSpace.Opens.coe_eq_univ, ← TopologicalSpace.Closeds.coe_eq_empty]
  exact Set.compl_univ_iff

/-- The generator bound depends only on the isomorphism class. -/
theorem fiberRankLELocus_congr {M N : Y.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ N) (n : ℕ) :
    M.fiberRankLELocus n = N.fiberRankLELocus n := by
  simpa only [Scheme.Hom.id_preimage] using
    (M.fiberRankLELocus_eq_preimage n (𝟙 Y) ((pullbackId Y).app M ≪≫ e)).symm

/-- On an arbitrary test scheme the generator bound is detected by
the corresponding Fitting ideal. -/
theorem range_subset_fiberRankLELocus_iff_fittingIdeal_eq_top (p : T ⟶ Y) (n : ℕ) :
    Set.range p ⊆ M.fiberRankLELocus n ↔
      ((pullback p).obj M).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n = ⊤ := by
  rw [← fiberRankLELocus_eq_top_iff_fittingIdeal_eq_top, fiberRankLELocus_pullback,
    Scheme.Hom.preimage_eq_top_iff_range_subset]

/-- Outside the support every generator bound holds. -/
theorem mem_stalkSupport_of_notMem_fiberRankLELocus {x : Y} {n : ℕ}
    (h : x ∉ M.fiberRankLELocus n) : x ∈ M.stalkSupport := by
  rw [stalkSupport_eq_fittingIdeal]
  have h₀ := mt (fun hx : x ∈ M.fiberRankLELocus 0 ↦
    M.fiberRankLELocus_monotone (Nat.zero_le n) hx) h
  rw [fiberRankLELocus_def] at h₀
  exact not_not.mp h₀

end Modules

end AlgebraicGeometry.Scheme
