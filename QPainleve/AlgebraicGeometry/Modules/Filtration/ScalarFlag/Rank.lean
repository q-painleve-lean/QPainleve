/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # The subbundles of a scalar flag -/

public noncomputable section

open CategoryTheory Subobject
open CategoryTheory.Limits hiding pullback
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag

universe u

variable {Y T : Scheme.{u}} {M : Y.Modules} {n : ℕ}
    {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {L : Fin (n + 1) → Subobject M}

/-- Quasicoherence propagates from the bottom step by successive extensions.
The bottom step need not be of finite type. -/
theorem quasi (h : IsScalarFlag b t d U V L) (hu : (U : Y.Modules).IsQuasicoherent)
    (i : Fin (n + 1)) : (L i : Y.Modules).IsQuasicoherent := by
  induction i using Fin.induction with
  | zero => rwa [h.first]
  | succ i ih =>
    exact (isQuasicoherent Y).prop_X₂_of_shortExact
      (TauCeti.cokernelSequence_shortExact (ofLE _ _ (h.mono i.castSucc_le_succ))) ih
      (isQuasicoherent_of_isFiniteLocallyFree _ (isVectorBundleOfRank_iff.mp (h.rank i)).choose)

/-- Each step stays a submodule after any base change preserving the
inclusion of the upper bound. This uses flatness of each successive quotient. -/
theorem mono_pullback (h : IsScalarFlag b t d U V L) (f : T ⟶ Y)
    (hv : Mono ((pullback f).map V.arrow)) (i : Fin (n + 1)) :
    Mono ((pullback f).map (L i).arrow) := by
  induction i using Fin.reverseInduction with
  | last => rwa [h.last]
  | cast i ih =>
    let j := ofLE _ _ (h.mono i.castSucc_le_succ)
    have hj : Mono ((pullback f).map j) :=
      (shortExact_map_pullback_of_isFiniteLocallyFree_X₃ f
        (TauCeti.cokernelSequence_shortExact j)
        (isVectorBundleOfRank_iff.mp (h.rank i)).choose).mono_f
    rw [← ofLE_arrow (h.mono i.castSucc_le_succ), Functor.map_comp]
    exact mono_comp ((pullback f).map j) _

/-- Adding the rank of the new quotient computes the new step rank. -/
private theorem add_rank {A B : Y.Modules} (j : A ⟶ B) [Mono j] {r s : ℕ}
    (hr : isVectorBundleOfRank Y r A) (hs : isVectorBundleOfRank Y s (cokernel j)) :
    isVectorBundleOfRank Y (r + s) B := by
  obtain ⟨ha, ha'⟩ := isVectorBundleOfRank_iff.mp hr
  obtain ⟨hc, hc'⟩ := isVectorBundleOfRank_iff.mp hs
  exact (FiniteLocallyFreeSheaf.FixedRank.ofShortExact
    (E := ⟨⟨A, ha⟩, ha'⟩) (G := ⟨⟨_, hc⟩, hc'⟩) (M := B)
    (f := j) (g := cokernel.π j) (hz := cokernel.condition j)
    (TauCeti.cokernelSequence_shortExact j)).isVectorBundleOfRank_obj_obj

/-- Ranks of the individual subbundles in a flag starting at zero. -/
theorem step_rank (h : IsScalarFlag b t d ⊥ V L) (i : Fin (n + 1)) :
    isVectorBundleOfRank Y (∑ j : Fin i.val, d (Fin.castLE (Nat.le_of_lt_succ i.isLt) j))
      (L i : Y.Modules) := by
  induction i using Fin.induction with
  | zero =>
    rw [h.first]
    let F := FiniteLocallyFreeSheaf.FixedRank.free Y 0
    have hz := F.obj.isZero_obj_iff_forall_rank_eq_zero.mpr F.rank_apply
    exact (isVectorBundleOfRank Y 0).prop_of_iso
      (hz.isoZero ≪≫ botCoeIsoZero.symm) F.isVectorBundleOfRank_obj_obj
  | succ i ih =>
    erw [Fin.sum_univ_castSucc (n := i.val)]
    exact add_rank (ofLE _ _ (h.mono i.castSucc_le_succ)) ih (h.rank i)

/-- The rank of the ambient sheaf follows from the ordered factor ranks. -/
theorem total_rank (h : IsScalarFlag b t d ⊥ ⊤ L) :
    isVectorBundleOfRank Y (∑ i, d i) M := by
  have H := h.step_rank (Fin.last n)
  rw [h.last] at H
  exact (isVectorBundleOfRank Y (∑ i, d i)).prop_of_iso
    (asIso (⊤ : Subobject M).arrow) H

end AlgebraicGeometry.Scheme.Modules.Filtration.IsScalarFlag
