/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Stratum
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Clopen
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.LocallyFree
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-! # Openness of the graph condition for a flat family -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}

include hM in
/-- For a bundle direct image on affine support the graph condition
on any cartesian test scheme is detected by the image of its points. -/
theorem graphLineProperty_pullback_iff_range_subset
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    (hF : isFiniteLocallyFree S ((pushforward f).obj M)) (H : IsPullback p q f g) :
    q.graphLineProperty ((pullback p).core.obj ⟨M⟩) ↔
      Set.range g ⊆ (FiniteLocallyFreeSheaf.rankLocus ⟨_, hF⟩ 1) := by
  rw [f.graphLineProperty_pullback_iff_of_affine_support ⟨M⟩ hM H, ← isVectorBundleOfRank_one]
  exact FiniteLocallyFreeSheaf.isVectorBundleOfRank_pullback_iff_range_subset ⟨_, hF⟩ g 1

variable [IsFinite ((M.annihilator hM).subschemeι ≫ f)]

/-- With finite support and a bundle direct image, the graph stratum
is exactly the clopen part where the direct image has rank one. -/
theorem graphLineStratum_eq_rankLocus
    (hF : isFiniteLocallyFree S ((pushforward f).obj M)) :
    f.graphLineStratum M hM =
      Subobject.mk (Scheme.Opens.ι (X := S)
        (FiniteLocallyFreeSheaf.rankLocus ⟨_, hF⟩ 1).toOpens) := by
  let E : FiniteLocallyFreeSheaf S := ⟨_, hF⟩
  have := isQuasicoherent_of_isFiniteLocallyFree _ hF
  have := hF.2
  let hE := fun U : S.affineOpens ↦
    ((pushforward f).obj M).finite_sections_of_isAffineOpen _ U.property
  exact (f.graphLineStratum_eq_rankStratum M hM hE).trans (E.rankStratum_eq_rankLocus hE 1)

/-- For a flat family with finite support and finitely presented
direct image the graph stratum is both open and closed. -/
theorem isOpenImmersion_and_isClosedImmersion_graphLineStratum
    [((pushforward f).obj M).IsFinitePresentation] (hf : M.IsFlatOver f) :
    IsOpenImmersion (f.graphLineStratum M hM).arrow ∧
      IsClosedImmersion (f.graphLineStratum M hM).arrow := by
  have hF := (isFiniteLocallyFree_pushforward_iff f M hM).mpr ⟨inferInstance, hf⟩
  let E : FiniteLocallyFreeSheaf S := ⟨_, hF⟩
  let V : S.Opens := (E.rankLocus 1).toOpens
  have : IsClosedImmersion V.ι := V.isClosedImmersion_ι_iff.mpr (E.rankLocus 1).isClosed
  rw [f.graphLineStratum_eq_rankLocus M hM hF, ← Subobject.underlyingIso_hom_comp_eq_mk]
  exact ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme.Hom
