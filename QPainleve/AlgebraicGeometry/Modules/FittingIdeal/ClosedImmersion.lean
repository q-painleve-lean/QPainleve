/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.FiberRank
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.FittingIdeal

/-! # Local generator bounds under closed immersions -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Modules

open TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]

/-- A closed immersion preserves the generator bound exactly, including
at points of the ambient scheme outside its image. -/
@[simp] theorem fiberRankLELocus_pushforward_eq_top_iff (i : X ⟶ Y) [IsClosedImmersion i] (n : ℕ) :
    ((pushforward i).obj M).fiberRankLELocus n = ⊤ ↔ M.fiberRankLELocus n = ⊤ := by
  let e : (pullback i).obj ((pushforward i).obj M) ≅ M :=
    asIso ((pullbackPushforwardAdjunction i).counit.app M)
  rw [fiberRankLELocus_eq_preimage _ n i e, Scheme.Hom.preimage_eq_top_iff_range_subset]
  refine ⟨fun h ↦ h.symm ▸ Set.subset_univ _, fun h ↦ top_le_iff.mp fun y _ ↦ ?_⟩
  by_contra hn
  have hs := mem_stalkSupport_of_notMem_fiberRankLELocus _ hn
  rw [stalkSupport_pushforward i i.isClosedEmbedding] at hs
  exact hn (h (Set.image_subset_range _ _ hs))

/-- A line on a closed subscheme is locally cyclic on the ambient scheme. -/
@[simp high] theorem fiberRankLELocus_pushforward_line_eq_top (i : X ⟶ Y) [IsClosedImmersion i]
    (L : InvertibleSheaf X) : ((pushforward i).obj L.obj).fiberRankLELocus 1 = ⊤ := by
  rw [fiberRankLELocus_pushforward_eq_top_iff, fiberRankLELocus_eq_top_iff_fittingIdeal_eq_top]
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have h := (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mp L.property
  exact (E.fittingIdeal_eq_top_iff _).mpr fun x ↦ (h x).le

end AlgebraicGeometry.Scheme.Hom
