/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Rank

/-! # The whole interval of a scalar flag

With at least one factor, the lowering equations induce an endomorphism on the entire interval.
In particular its rank can be read from its ordered factors even when
the respective eigenvalues coincide.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject CategoryTheory.Limits
open TauCeti.SubquotientPresentation
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag

variable {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ} [NeZero n]
    {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {L : Fin (n + 1) → Subobject M}
    (h : IsScalarFlag b t d U V L)

include h

/-- The operator respects both endpoints of the interval. -/
theorem stable :
    (Subobject.exists b).obj U ≤ U ∧ (Subobject.exists b).obj V ≤ V := by
  constructor
  · apply (existsPullbackAdj b).gc.le_iff_le.mpr
    rw [← h.first]
    exact (h.graded_action 0).B_le_pullback
  · apply (existsPullbackAdj b).gc.le_iff_le.mpr
    rw [← h.last]
    let i : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩
    have e : Fin.last n = i.succ := by ext; simp [i]; have := NeZero.pos n; omega
    rw [e]
    exact (h.graded_action i).Z_le_pullback

variable (hu : U ≤ V)

/-- The action induced on the full graded piece. -/
def intervalOperator (h : IsScalarFlag b t d U V L) (hu : U ≤ V) :
    cokernel (ofLE U V hu) ⟶ cokernel (ofLE U V hu) :=
  let P := quotient U V hu
  P.mapInduced P b h.stable.2 h.stable.1

theorem intervalOperator_eq_mapInduced :
    let P := quotient U V hu
    h.intervalOperator hu = P.mapInduced P b h.stable.2 h.stable.1 := by rfl

theorem mapsTo_intervalOperator :
    let P := quotient U V hu
    P.MapsTo P b (h.intervalOperator hu) :=
  mapsTo_mapInduced (quotient U V hu) (quotient U V hu) b h.stable.2 h.stable.1

/-- The actual flag on the full quotient. -/
theorem on_quotient :
    IsScalarFlag (h.intervalOperator hu) t d ⊥ ⊤ ((quotient U V hu).image ∘ L) := by
  have hf := (((h.mapsTo_intervalOperator hu).scalarFlagEquiv t d).symm ⟨L, h⟩).property
  convert hf using 1
  exact funext fun i ↦ ((h.mapsTo_intervalOperator hu).scalarFlagEquiv_symm_apply t d ⟨L, h⟩ i).symm

omit [NeZero n] in
/-- The rank of the full quotient is the sum of the factor ranks, even for an empty flag. -/
theorem interval_rank :
    isVectorBundleOfRank Y (∑ i, d i) (cokernel (ofLE U V hu)) := by
  by_cases hn : n = 0
  · subst n
    have e : U = V := h.first.symm.trans h.last
    subst V
    rw [ofLE_refl, Fin.sum_univ_zero]
    let F := FiniteLocallyFreeSheaf.FixedRank.free Y 0
    have hz := F.obj.isZero_obj_iff_forall_rank_eq_zero.mpr F.rank_apply
    exact (isVectorBundleOfRank Y 0).prop_of_iso
      (hz.isoZero ≪≫ (isZero_cokernel_of_epi (𝟙 _)).isoZero.symm)
      F.isVectorBundleOfRank_obj_obj
  · have : NeZero n := ⟨hn⟩
    exact (h.on_quotient hu).total_rank

end AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag
