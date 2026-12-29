/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.FittingIdeal
public import QPainleve.AlgebraicGeometry.IdealSheaf.OpenPart
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.FiberRank
import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! # The locally closed stratum of constant rank -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

/-- The locally closed subscheme representing base changes on which the
sheaf becomes locally free of rank `r`. Lower Fitting ideals are combined
so that rank zero is covered by the same definition. -/
def rankStratum (r : ℕ) : Subobject X :=
  (⨆ k < r, M.fittingIdeal hM k).openPart (M.fittingIdeal hM r).support.compl

theorem rankStratum_def (r : ℕ) :
    M.rankStratum hM r =
      (⨆ k < r, M.fittingIdeal hM k).openPart (M.fittingIdeal hM r).support.compl := by rfl

instance isImmersion_rankStratum (r : ℕ) : IsImmersion (M.rankStratum hM r).arrow := by
  rw [rankStratum_def]
  infer_instance

/-- At positive rank only the immediately preceding ideal is needed. -/
theorem rankStratum_succ (r : ℕ) :
    M.rankStratum hM (r + 1) =
      (M.fittingIdeal hM r).openPart (M.fittingIdeal hM (r + 1)).support.compl := by
  rw [rankStratum_def]
  congr 1
  simpa only [Nat.lt_succ_iff] using biSup_le_eq_of_monotone (M.fittingIdeal_monotone hM) r

/-- Universal property on arbitrary schemes, including nonreduced ones. -/
@[simp] theorem rankStratum_factors_iff (r : ℕ) (g : Y ⟶ X) :
    (M.rankStratum hM r).Factors g ↔
      isVectorBundleOfRank Y r ((pullback g).obj M) := by
  rw [rankStratum_def, IdealSheafData.openPart_factors_iff,
    M.isVectorBundleOfRank_pullback_iff_fittingIdeal hM]
  simp only [iSup_le_iff]

/-- A point lies in the stratum precisely when the fibre over its residue field
has the prescribed rank. -/
theorem mem_range_rankStratum_iff (r : ℕ) (x : X) :
    x ∈ Set.range (M.rankStratum hM r).arrow ↔
      isVectorBundleOfRank (Spec (X.residueField x)) r
        ((pullback (X.fromSpecResidueField x)).obj M) := by
  rw [← rankStratum_factors_iff (hM := hM), Subobject.factors_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact (M.rankStratum hM r).arrow.exists_comp_eq_fromSpecResidueField hy
  · rintro ⟨g, hg⟩
    refine ⟨g default, ?_⟩
    exact (congrArg (fun f : Spec (X.residueField x) ⟶ X ↦ f default) hg).trans
      (X.fromSpecResidueField_apply x _)

/-- The zero stratum is the open where the fibre vanishes. -/
theorem rankStratum_zero [M.IsFiniteType] :
    M.rankStratum hM 0 = Subobject.mk (M.fiberRankLELocus 0).ι := by
  have aux {T : Scheme.{u}} (g : T ⟶ X) :
      (M.rankStratum hM 0).Factors g ↔ (Subobject.mk (M.fiberRankLELocus 0).ι).Factors g := by
    rw [rankStratum_def, IdealSheafData.openPart_factors_iff,
      IsOpenImmersion.mk_factors_iff, Scheme.Opens.range_ι, fiberRankLELocus_def]
    simp
  exact le_antisymm (Subobject.le_of_factors ((aux _).mp (Subobject.factors_self _)))
    (Subobject.le_of_factors ((aux _).mpr (Subobject.factors_self _)))

/-- Pulling the sheaf to its rank stratum gives a bundle of the specified rank. -/
theorem isVectorBundleOfRank_rankStratum (r : ℕ) :
    isVectorBundleOfRank (M.rankStratum hM r : Scheme) r
      ((pullback (M.rankStratum hM r).arrow).obj M) :=
  (M.rankStratum_factors_iff hM r _).mp (Subobject.factors_self _)

/-- The stratum commutes with arbitrary change of base, even at the
level of its nilpotent structure. -/
@[simp] theorem rankStratum_pullback (g : Y ⟶ X) (r : ℕ) :
    letI := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
    ((pullback g).obj M).rankStratum
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) r =
        (Subobject.pullback g).obj (M.rankStratum hM r) := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  rw [rankStratum_def, rankStratum_def, IdealSheafData.pullback_openPart]
  simp only [fittingIdeal_pullback, (IdealSheafData.map_gc g).l_iSup₂,
    IdealSheafData.compl_support_comap]

/-- Isomorphic sheaves define the same stratum as a subobject. -/
theorem rankStratum_congr {N : X.Modules} [N.IsQuasicoherent]
    (hN : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(N, U))
    (e : M ≅ N) (r : ℕ) : M.rankStratum hM r = N.rankStratum hN r := by
  rw [rankStratum_def, rankStratum_def]
  simp only [fittingIdeal_congr hM e]

end AlgebraicGeometry.Scheme.Modules
