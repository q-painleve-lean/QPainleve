/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.FittingIdeal
import QPainleve.RingTheory.FittingIdeal.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! # Fitting equations for vector bundles of fixed rank -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

/-- The rank condition on a finite type sheaf is the intersection of
an open condition and closed equations, even without finite presentation. -/
theorem isVectorBundleOfRank_iff_fittingIdeal (r : ℕ) :
    isVectorBundleOfRank X r M ↔
      M.fittingIdeal hM r = ⊤ ∧ ∀ k < r, M.fittingIdeal hM k = ⊥ := by
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := isVectorBundleOfRank_iff.mp h
    let E : FiniteLocallyFreeSheaf X := ⟨M, hl⟩
    have H := (E.isConstantRank_iff r).mp hr
    exact ⟨(E.fittingIdeal_eq_top_iff hM).mpr fun x ↦ (H x).le,
      fun k hk ↦ (E.fittingIdeal_eq_bot_iff hM).mpr fun x ↦ (H x).symm ▸ hk⟩
  rintro ⟨hr, h⟩
  have H (U : X.affineOpens) : Module.Projective Γ(X, U) Γ(M, U) ∧
      ∀ p : PrimeSpectrum Γ(X, U), Module.rankAtStalk Γ(M, U) p = r := by
    have := hM U
    rw [Module.projective_rankAtStalk_iff_fittingIdeal]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← fittingIdeal_ideal M hM, hr, IdealSheafData.ideal_top, Pi.top_apply]
    · rw [← fittingIdeal_ideal M hM, h k hk, IdealSheafData.ideal_bot, Pi.bot_apply]
  have hl := M.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦
    ⟨hM ⟨U, hU⟩, (H ⟨U, hU⟩).1⟩
  let E : FiniteLocallyFreeSheaf X := ⟨M, hl⟩
  exact isVectorBundleOfRank_iff.mpr ⟨hl, (E.isConstantRank_iff r).mpr
    ((E.forall_rankAtStalk_sections_iff (P := (· = r))).mp fun U ↦ (H U).2)⟩

/-- A test scheme sees a bundle of rank `r` precisely when it lands
in the open of the `r`-th Fitting ideal and kills every lower ideal.
The kernel condition is scheme-theoretic. -/
theorem isVectorBundleOfRank_pullback_iff_fittingIdeal (g : Y ⟶ X) (r : ℕ) :
    isVectorBundleOfRank Y r ((pullback g).obj M) ↔
      Set.range g ⊆ (M.fittingIdeal hM r).support.compl ∧
        ∀ k < r, M.fittingIdeal hM k ≤ g.ker := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  rw [isVectorBundleOfRank_iff_fittingIdeal _
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property),
    fittingIdeal_pullback, IdealSheafData.comap_eq_top_iff,
    Scheme.Hom.preimage_eq_top_iff_range_subset]
  refine and_congr Iff.rfl (forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_)
  rw [fittingIdeal_pullback, ← IdealSheafData.le_ker_iff_comap_eq_bot]

end AlgebraicGeometry.Scheme.Modules
