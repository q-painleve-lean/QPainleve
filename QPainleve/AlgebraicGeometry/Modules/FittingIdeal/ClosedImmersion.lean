/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.GeneratorLocus
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.FittingIdeal

/-! # Local generator bounds under closed immersions -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    [N.IsQuasicoherent] [N.IsFiniteType]

theorem generatorLocus_congr (e : M ≅ N) (n : ℕ) :
    M.generatorLocus n = N.generatorLocus n := by
  rw [generatorLocus_def, generatorLocus_def]
  exact congrArg (fun I : X.IdealSheafData ↦ I.support.compl)
    (fittingIdeal_congr (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) e n)

variable (M)

/-- Outside the support every generator bound holds. -/
theorem mem_stalkSupport_of_notMem_generatorLocus {x : X} {n : ℕ}
    (h : x ∉ M.generatorLocus n) : x ∈ M.stalkSupport := by
  rw [stalkSupport_eq_fittingIdeal]
  apply IdealSheafData.support_antitone (M.fittingIdeal_monotone _ (Nat.zero_le n))
  rw [generatorLocus_def] at h
  exact not_not.mp h

/-- A closed immersion preserves the generator bound exactly, including
at points of the ambient scheme outside its image. -/
theorem generatorLocus_pushforward_eq_top_iff (i : X ⟶ Y) [IsClosedImmersion i] (n : ℕ) :
    ((pushforward i).obj M).generatorLocus n = ⊤ ↔ M.generatorLocus n = ⊤ := by
  let e : (pullback i).obj ((pushforward i).obj M) ≅ M :=
    asIso ((pullbackPushforwardAdjunction i).counit.app M)
  have he := generatorLocus_congr e n
  rw [generatorLocus_pullback] at he
  rw [← he, Scheme.Hom.preimage_eq_top_iff_range_subset]
  refine ⟨fun h ↦ h.symm ▸ Set.subset_univ _, fun h ↦ top_le_iff.mp fun y _ ↦ ?_⟩
  by_contra hn
  have hs := mem_stalkSupport_of_notMem_generatorLocus _ hn
  rw [stalkSupport_pushforward i i.isClosedEmbedding] at hs
  exact hn (h (Set.image_subset_range _ _ hs))

/-- A line on a closed subscheme is locally cyclic on the ambient scheme. -/
theorem generatorLocus_pushforward_line (i : X ⟶ Y) [IsClosedImmersion i]
    (L : InvertibleSheaf X) : ((pushforward i).obj L.obj).generatorLocus 1 = ⊤ := by
  rw [generatorLocus_pushforward_eq_top_iff, generatorLocus_def]
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have h := (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mp L.property
  have hF : L.obj.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 1 = ⊤ :=
    (E.fittingIdeal_eq_top_iff _).mpr fun x ↦ (h x).le
  rw [hF, (IdealSheafData.support_eq_bot_iff _).mpr rfl]
  exact top_le_iff.mp fun _ _ ↦ not_false

end AlgebraicGeometry.Scheme.Modules
