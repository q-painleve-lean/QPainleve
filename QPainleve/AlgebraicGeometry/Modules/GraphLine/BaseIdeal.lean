/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Geometric.Fiber
public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Line
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
import QPainleve.AlgebraicGeometry.VectorBundle.Rank.FittingIdeal
import QPainleve.AlgebraicGeometry.Scheme.GeometricPoint
public import QPainleve.AlgebraicGeometry.Morphisms.Thickening.GeometricFiber

/-!
# The base ideal of a family of geometric graph lines

The support of a proper family of geometric graph lines embeds as a
closed subscheme of the base with the same underlying space. Its ideal
cuts out exactly the tests on which the sheaf is a line on a closed
section. The ideal criterion only needs a closed immersion of the support
into the base and local cyclicity on the test scheme. In particular this recovers the line on
nonreduced test schemes without assuming flatness in advance.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X S Y T : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    {f : X ⟶ S} (h : M.HasGeometricGraphLines f)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finPull" p:max =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

/-- Once the support is a section, its line is the restriction of the family
to that section. Fiberwise cyclicity supplies the upper rank bound and the
annihilator supplies the lower bound. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.graphLineProperty_iff_isIso_support_of_locally_cyclic
    (f : X ⟶ S) (hc : M.fiberRankLELocus 1 = ⊤) :
    f.graphLineProperty ⟨M⟩ ↔ IsIso ((M.annihilator finM).subschemeι ≫ f) := by
  refine ⟨fun hM ↦ hM.isIso_support finM, fun hi ↦ ?_⟩
  let I := M.annihilator finM
  let s : SplitEpi f := ⟨I.sectionOfIsIso f, I.sectionOfIsIso_comp f⟩
  have : IsClosedImmersion s.section_ := by dsimp [s]; infer_instance
  have he : s.section_.ker = I := I.ker_sectionOfIsIso f
  let N := (pullback s.section_).obj M
  have htop : N.fittingIdeal (finPull s.section_) 1 = ⊤ := by
    apply (M.range_subset_fiberRankLELocus_iff_fittingIdeal_eq_top s.section_ 1).mp
    rw [hc]
    exact Set.subset_univ _
  have hN : SheafOfModules.isInvertible S N := by
    rw [← isVectorBundleOfRank_one, isVectorBundleOfRank_iff_fittingIdeal N (finPull s.section_)]
    refine ⟨htop, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    apply bot_unique
    refine N.fittingIdeal_zero_le_annihilator.trans ?_
    rw [annihilator_pullback_of_locally_cyclic M s.section_ htop, le_bot_iff,
      ← IdealSheafData.le_ker_iff_comap_eq_bot]
    exact he.ge
  have := isIso_unit_app_of_ker_ideal_le_annihilator s.section_ M fun U ↦
    (IdealSheafData.le_def.mp he.le U).trans_eq (M.annihilator_ideal finM U)
  exact (f.graphLineProperty_iff_exists_closed ⟨M⟩).mpr
    ⟨s, inferInstance, ⟨N, hN⟩,
      ⟨asIso ((pullbackPushforwardAdjunction s.section_).unit.app M)⟩⟩

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H

section

variable (hc : ((pullback p).obj M).fiberRankLELocus 1 = ⊤)
    [IsClosedImmersion
      ((M.annihilator (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)).subschemeι ≫ f)]

include hc

/-- The defining ideal of the closed immersion into the base also pulls
back exactly. -/
theorem ker_support_baseChange :
    ((((pullback p).obj M).annihilator (finPull p)).subschemeι ≫ q).ker =
      ((M.annihilator finM).subschemeι ≫ f).ker.comap g := by
  rw [annihilator_pullback_of_locally_cyclic M p
    ((fiberRankLELocus_eq_top_iff_fittingIdeal_eq_top _ 1).mp hc)]
  exact ((M.annihilator finM).comap_map_of_isPullback_of_isClosedImmersion_comp f H).symm

/-- The base ideal classifies graph lines on every test scheme, including
nilpotent thickenings. The recovered line need not be chosen in advance. -/
theorem graphLineProperty_pullback_iff_of_locally_cyclic :
    q.graphLineProperty ((pullback p).core.obj ⟨M⟩) ↔
      ((M.annihilator finM).subschemeι ≫ f).ker ≤ g.ker := by
  have hp := IdealSheafData.isPullback_subschemeMap_of_eq
    (annihilator_pullback_of_locally_cyclic M p
      ((fiberRankLELocus_eq_top_iff_fittingIdeal_eq_top _ 1).mp hc)) H
  have : IsClosedImmersion ((((pullback p).obj M).annihilator (finPull p)).subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp inferInstance
  change q.graphLineProperty ⟨(pullback p).obj M⟩ ↔ _
  rw [q.graphLineProperty_iff_isIso_support_of_locally_cyclic hc,
    IsClosedImmersion.isIso_iff_ker_eq_bot, ker_support_baseChange H hc,
    IdealSheafData.le_ker_iff_comap_eq_bot]

end

omit H

namespace HasGeometricGraphLines

include h

/-- At most one generator is needed locally on the ambient space.
This uses no properness assumption. -/
theorem fiberRankLELocus_one_eq_top : M.fiberRankLELocus 1 = ⊤ := by
  apply (Scheme.Opens.eq_top_iff_forall_geometric _).mpr
  intro K _ _ x
  let g := x ≫ f
  obtain ⟨σ, L, ⟨e⟩⟩ := (M.hasGeometricGraphLines_iff f).mp h K g
  have := isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id
  have ht := Scheme.Hom.fiberRankLELocus_pushforward_line_eq_top σ.section_ L
  rw [← fiberRankLELocus_congr e, fiberRankLELocus_pullback,
    Scheme.Hom.preimage_eq_top_iff_range_subset] at ht
  rintro _ ⟨y, rfl⟩
  let l := Limits.pullback.lift x (𝟙 _) (show x ≫ f = 𝟙 _ ≫ g by simp [g])
  exact ht ⟨l y, by rw [← Scheme.Hom.comp_apply]; simp [l]⟩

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

include H in
/-- For a proper family of geometric graph lines, the ideal detects graph
lines after arbitrary base change. -/
theorem graphLineProperty_pullback_iff :
    q.graphLineProperty ((pullback p).core.obj ⟨M⟩) ↔
      ((M.annihilator finM).subschemeι ≫ f).ker ≤ g.ker := by
  have := h.isThickening_support
  exact graphLineProperty_pullback_iff_of_locally_cyclic H
    (h.of_isPullback H).fiberRankLELocus_one_eq_top

end HasGeometricGraphLines

end AlgebraicGeometry.Scheme.Modules
