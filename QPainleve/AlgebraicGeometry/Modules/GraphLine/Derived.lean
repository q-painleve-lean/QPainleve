/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseIdeal
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
import QPainleve.AlgebraicGeometry.Modules.GraphLine.ClosedModel
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Recovering a graph and its line from a complex on a test scheme

After local cancellation in §5.6 the complex is concentrated in degree zero.
Before flatness is known, the support ideal tests whether it comes from a
section. In that case the line is the degree-zero cohomology of the total
direct image, and the original annihilator determines the graph as a scheme.
-/

public section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules.HasGeometricGraphLines

variable {X S Y T : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    {f : X ⟶ S} (h : M.HasGeometricGraphLines f)
    {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{w'} T.Modules]

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)

variable [IsProper
    ((M.annihilator (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)).subschemeι ≫ f)]
    (K : DerivedCategory Y.Modules) [K.IsGE 0] [K.IsLE 0]
    (e : (homologyFunctor Y.Modules 0).obj K ≅ (pullback p).obj M)

local notation "L" =>
  Functor.obj (homologyFunctor (Scheme.Modules T) 0) (Functor.obj (Scheme.Hom.totalDirectImage q) K)

private noncomputable def directImageIso
    {N : Y.Modules} (d : K ≅ (singleFunctor Y.Modules 0).obj N) :
    L ≅ (pushforward q).obj N :=
  (homologyFunctor T.Modules 0).mapIso (q.totalDirectImage.mapIso d) ≪≫
    (q.totalDirectImageHomologyIso 0).app N ≪≫ q.higherDirectImageZeroIso.app N

include h H e

/-- After cancellation, the line condition on the derived direct image
is precisely the vanishing of the base ideal on the test. This lets one
apply the reconstruction criterion without assuming relative flatness. -/
theorem isInvertible_homology_totalDirectImage_iff_ker_le :
    SheafOfModules.isInvertible T L ↔ ((M.annihilator finM).subschemeι ≫ f).ker ≤ g.ker := by
  have := h.isThickening_support
  have := isIso_pushforwardBaseChange_app_of_affine_support H M finM
  let d := isoSingleFunctorHomology K 0 ≪≫ (singleFunctor Y.Modules 0).mapIso e
  rw [← h.graphLineProperty_pullback_iff H,
    f.graphLineProperty_pullback_iff_of_affine_support ⟨M⟩ finM H]
  exact (SheafOfModules.isInvertible T).prop_iff_of_iso
    (directImageIso (q := q) K d ≪≫ (asIso ((pushforwardBaseChange H.toCommSq).app M)).symm)

/-- The base ideal vanishes on a test exactly when the complex is the line
recovered from its total direct image on a unique closed section. Its graph
ideal is the pullback of the original annihilator, even on nonreduced tests. -/
theorem ker_le_iff_existsUnique_section_totalDirectImage :
    ((M.annihilator finM).subschemeι ≫ f).ker ≤ g.ker ↔
      SheafOfModules.isInvertible T L ∧
        ∃! s : SplitEpi q, IsClosedImmersion s.section_ ∧
          (M.annihilator finM).comap p = s.section_.ker ∧
          Nonempty (K ≅ (singleFunctor Y.Modules 0).obj ((pushforward s.section_).obj L)) := by
  let N := (pullback p).obj M
  let d : K ≅ (singleFunctor Y.Modules 0).obj N :=
    isoSingleFunctorHomology K 0 ≪≫ (singleFunctor Y.Modules 0).mapIso e
  let a := directImageIso (q := q) K d
  rw [← h.graphLineProperty_pullback_iff H]
  change q.graphLineProperty ⟨N⟩ ↔ _
  constructor
  · intro hn
    have hl := (SheafOfModules.isInvertible T).prop_of_iso a.symm hn.isInvertible_pushforward
    have finN := fun U : Y.affineOpens ↦ N.finite_sections_of_isAffineOpen U.val U.property
    have := hn.isIso_support finN
    obtain ⟨s, hs, _, ⟨b⟩⟩ := q.exists_section_of_invertible_pushforward N finN
      hn.isInvertible_pushforward
    let c := b ≪≫ (pushforward s.section_).mapIso a.symm
    refine ⟨hl, s, ⟨hs, M.comap_annihilator_eq_ker_of_iso_pushforward_line p s.section_
      ⟨L, hl⟩ c, ⟨d ≪≫ (singleFunctor Y.Modules 0).mapIso c⟩⟩, ?_⟩
    rintro t ⟨_, _, ⟨b'⟩⟩
    exact Scheme.Hom.eq_of_iso_pushforward_line t s ⟨L, hl⟩
      ((singleFunctor Y.Modules 0).preimageIso (b'.symm ≪≫ d) ≪≫ c)
  · rintro ⟨hl, s, ⟨hs, _, ⟨b⟩⟩, _⟩
    exact (q.graphLineProperty_iff_exists_closed _).mpr
      ⟨s, hs, ⟨L, hl⟩, ⟨(singleFunctor Y.Modules 0).preimageIso (d.symm ≪≫ b)⟩⟩

end AlgebraicGeometry.Scheme.Modules.HasGeometricGraphLines
