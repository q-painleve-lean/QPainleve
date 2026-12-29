/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Geometric
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Line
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

variable {X S Y T : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]
    {f : X ⟶ S} (h : M.HasGeometricGraphLines f)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

include h

/-- At most one generator is needed locally on the ambient space.
This uses no properness assumption. -/
theorem cyclic [M.IsFiniteType] : M.generatorLocus 1 = ⊤ := by
  apply (M.generatorLocus_eq_top_iff_geometric_fibres f 1).mpr
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := h K g
  have := isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id
  rw [generatorLocus_congr e, generatorLocus_pushforward_line]

/-- Consequently the annihilator of the whole module commutes with
arbitrary pullback, including maps which are not changes of base. -/
theorem annihilator_pullback (p : Y ⟶ X)
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V) Γ((pullback p).obj M, V)) :
    ((pullback p).obj M).annihilator hN = (M.annihilator hM).comap p := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  apply (isIso_supportComparison_iff p M hM hN).mp
  apply isIso_supportComparison_of_range_subset
  rw [h.cyclic]
  exact Set.subset_univ _

variable [IsProper ((M.annihilator hM).subschemeι ≫ f)]

/-- The projection of the scheme-theoretic support is a surjective
closed immersion. The base may have extra nilpotents. -/
theorem isThickening_support : IsThickening ((M.annihilator hM).subschemeι ≫ f) := by
  rw [Scheme.Hom.isThickening_iff_geometric]
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := h K g
  have := isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id
  exact M.isIso_support_baseChange_of_graph_line hM f (IsPullback.of_hasPullback f g) σ L e

/-- On a reduced base the closed immersion is already an isomorphism. -/
theorem isIso_support_of_isReduced [IsReduced S] :
    IsIso ((M.annihilator hM).subschemeι ≫ f) := by
  have := h.isThickening_support hM
  exact isIso_of_isClosedImmersion_of_surjective _

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V) Γ((pullback p).obj M, V))

include H

/-- The defining ideal of the closed immersion into the base also pulls
back exactly. -/
theorem ker_support_baseChange :
    ((((pullback p).obj M).annihilator hN).subschemeι ≫ q).ker =
      ((M.annihilator hM).subschemeι ≫ f).ker.comap g := by
  have := h.isThickening_support hM
  exact IdealSheafData.ker_eq_comap_of_isPullback _
    (IdealSheafData.isPullback_subschemeMap_of_eq (h.annihilator_pullback hM p hN) H).flip

/-- A test family has support isomorphic to its base exactly when its
structure map kills the base ideal. -/
theorem isIso_support_baseChange_iff :
    IsIso ((((pullback p).obj M).annihilator hN).subschemeι ≫ q) ↔
      ((M.annihilator hM).subschemeι ≫ f).ker ≤ g.ker := by
  have := h.isThickening_support hM
  have : IsClosedImmersion ((((pullback p).obj M).annihilator hN).subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IdealSheafData.isPullback_subschemeMap_of_eq (h.annihilator_pullback hM p hN) H)
      inferInstance
  rw [IsClosedImmersion.isIso_iff_ker_eq_bot, h.ker_support_baseChange hM H hN,
    IdealSheafData.le_ker_iff_comap_eq_bot]

include hM in
/-- Even over a nonreduced base, every reduced test scheme kills the
base ideal. -/
theorem isIso_support_baseChange_of_isReduced [IsReduced T] :
    IsIso ((((pullback p).obj M).annihilator hN).subschemeι ≫ q) := by
  have := h.isThickening_support hM
  exact (h.isIso_support_baseChange_iff hM H hN).mpr (IsThickening.ker_le_ker _ g)

end HasGeometricGraphLines

end AlgebraicGeometry.Scheme.Modules
