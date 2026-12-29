/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Geometric.Fiber
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Line
import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Comparison
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Relative
public import QPainleve.AlgebraicGeometry.Morphisms.Thickening.GeometricFiber

/-!
# The base ideal of a family of geometric graph lines

The support of a proper family of geometric graph lines embeds as a
closed subscheme of the base with the same underlying space. Its ideal
is the exact obstruction to the support projecting isomorphically to
the base, functorially on all test schemes.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

namespace HasGeometricGraphLines

variable {X S Y T : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    {f : X ⟶ S} (h : M.HasGeometricGraphLines f)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finPull" p:max =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

include h

/-- At most one generator is needed locally on the ambient space.
This uses no properness assumption. -/
theorem fiberRankLELocus_one_eq_top : M.fiberRankLELocus 1 = ⊤ := by
  apply (M.fiberRankLELocus_eq_top_iff_geometric_fibers f 1).mpr
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := (M.hasGeometricGraphLines_iff f).mp h K g
  have := isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id
  rw [fiberRankLELocus_congr e, Scheme.Hom.fiberRankLELocus_pushforward_line_eq_top]

/-- Consequently the annihilator of the whole module commutes with
arbitrary pullback, including maps which are not changes of base. -/
theorem annihilator_pullback (p : Y ⟶ X) :
    ((pullback p).obj M).annihilator (finPull p) = (M.annihilator finM).comap p := by
  apply annihilator_pullback_of_locally_cyclic M p
  apply (M.range_subset_fiberRankLELocus_iff_fittingIdeal_eq_top p 1).mp
  rw [h.fiberRankLELocus_one_eq_top]
  exact Set.subset_univ _

variable [IsProper
  ((M.annihilator (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)).subschemeι ≫ f)]

/-- The projection of the scheme-theoretic support is a surjective
closed immersion. The base may have extra nilpotents. -/
theorem isThickening_support : IsThickening ((M.annihilator finM).subschemeι ≫ f) := by
  rw [Scheme.Hom.isThickening_iff_geometric]
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := (M.hasGeometricGraphLines_iff f).mp h K g
  have := isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id
  exact M.isIso_support_baseChange_of_graph_line f (IsPullback.of_hasPullback f g) σ L e

/-- On a reduced base the closed immersion is already an isomorphism. -/
theorem isIso_support_of_isReduced [IsReduced S] :
    IsIso ((M.annihilator finM).subschemeι ≫ f) := by
  have := h.isThickening_support
  exact isIso_of_isClosedImmersion_of_surjective _

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H

/-- The defining ideal of the closed immersion into the base also pulls
back exactly. -/
theorem ker_support_baseChange :
    ((((pullback p).obj M).annihilator (finPull p)).subschemeι ≫ q).ker =
      ((M.annihilator finM).subschemeι ≫ f).ker.comap g := by
  have := h.isThickening_support
  exact IdealSheafData.ker_eq_comap_of_isPullback _
    (IdealSheafData.isPullback_subschemeMap_of_eq (h.annihilator_pullback p) H).flip

/-- A test family has support isomorphic to its base exactly when its
structure map kills the base ideal. -/
theorem isIso_support_baseChange_iff :
    IsIso ((((pullback p).obj M).annihilator (finPull p)).subschemeι ≫ q) ↔
      ((M.annihilator finM).subschemeι ≫ f).ker ≤ g.ker := by
  have := h.isThickening_support
  exact isIso_support_baseChange_iff_of_annihilator_eq M p f H
    (h.annihilator_pullback p)

/-- Even over a nonreduced base, every reduced test scheme kills the
base ideal. -/
theorem isIso_support_baseChange_of_isReduced [IsReduced T] :
    IsIso ((((pullback p).obj M).annihilator (finPull p)).subschemeι ≫ q) := by
  have := h.isThickening_support
  exact (h.isIso_support_baseChange_iff H).mpr (IsThickening.ker_le_ker _ g)

end HasGeometricGraphLines

end AlgebraicGeometry.Scheme.Modules
